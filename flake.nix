{
  description = "Nixie - Pure-Rust SMT solver";

  inputs = {
    emrep.url = "github:0kenx/emrep/v0.1.0";
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05";

    crane.url = "github:ipetkov/crane";

    flake-utils.url = "github:numtide/flake-utils";

    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    advisory-db = {
      url = "github:rustsec/advisory-db";
      flake = false;
    };
  };

  outputs = {
    self,
    nixpkgs,
    emrep,
    crane,
    flake-utils,
    rust-overlay,
    advisory-db,
    ...
  }:
    flake-utils.lib.eachDefaultSystem (system: let
      pkgs = import nixpkgs {
        inherit system;
        overlays = [(import rust-overlay)];
      };
      inherit (pkgs) lib;
      srcRoot = ./.;

      rustToolchain = pkgs.rust-bin.stable."1.100.0".default.override {
        extensions = [
          "rust-src"
          "clippy"
          "llvm-tools-preview"
        ];
        targets = ["wasm32-unknown-unknown"];
      };
      craneLib = (crane.mkLib pkgs).overrideToolchain rustToolchain;
      cargoLockExists = builtins.pathExists ./Cargo.lock;
      src =
        if cargoLockExists
        then
          lib.cleanSourceWith {
            src = srcRoot;
            filter = path: type:
              craneLib.filterCargoSources path type
              || lib.hasSuffix "deny.toml" path
              || lib.hasSuffix "clippy.toml" path
              # The TLA+ library `nixie-tla-explicit` embeds with `include_str!`.
              || lib.hasSuffix ".tla" path;
          }
        else srcRoot;

      nightlyRustfmt = let
        nightly = pkgs.rust-bin.nightly."2026-06-11".minimal.override {
          extensions = ["rustfmt"];
        };
      in
        pkgs.runCommand "nightly-rustfmt" {} ''
          mkdir -p $out/bin
          ln -s ${nightly}/bin/rustfmt $out/bin/rustfmt
          ln -s ${nightly}/bin/cargo-fmt $out/bin/cargo-fmt
        '';

      fuzzRustToolchain = pkgs.rust-bin.nightly."2026-06-11".default.override {
        extensions = [
          "rust-src"
          "llvm-tools-preview"
        ];
      };

      # Nightly with Miri (UB / out-of-bounds detection for the arena's
      # unsafe code) and rust-src. Kept on the same nightly pin as
      # fuzzRustToolchain so there is exactly one nightly in the closure.
      miriToolchain = pkgs.rust-bin.nightly."2026-06-11".default.override {
        extensions = [
          "rust-src"
          "miri"
        ];
      };

      rustCommonArgs = {
        inherit src;
        pname = "nixie-workspace";
        version = "0.4.8";
        strictDeps = true;
        cargoBuildCommand = "cargo build --release";
        cargoCheckCommand = "cargo check --release";
        cargoTestCommand = "cargo test --release";
        nativeBuildInputs =
          [
            pkgs.pkg-config
            pkgs.clang
          ]
          ++ lib.optionals pkgs.stdenv.isLinux [pkgs.mold];
        buildInputs = lib.optionals pkgs.stdenv.isDarwin [pkgs.libiconv];
        preBuild = ''
          unset RUSTC_WRAPPER
          unset SCCACHE_CACHE_SIZE
        '';
      };

      cargoArtifacts =
        if cargoLockExists
        then craneLib.buildDepsOnly rustCommonArgs
        else null;

      nixie-cli =
        if cargoLockExists
        then
          craneLib.buildPackage (rustCommonArgs
            // {
              inherit cargoArtifacts;
              pname = "nixie-cli";
              cargoExtraArgs = "--package nixie-cli --bin nixie";
            })
        else null;

      # The wasm-bindgen CLI, at the version the workspace's `wasm-bindgen`
      # crate locks: the CLI refuses a module built by a newer crate, and
      # nixpkgs' is older.  Upstream tags a release by its version, ships no
      # `Cargo.lock` (`nixie-wasm/wasm-bindgen-cli.Cargo.lock` is generated
      # for its tag), and the version is read from ours, so the two stay in
      # step; a bump of the crate changes the tag, and with it
      # `wasmBindgenHash` and that lockfile – `nix build .#wasm-bindgen-cli`
      # then says to what.
      wasmBindgenVersion =
        if cargoLockExists
        then
          let
            lock = lib.splitString "\n" (builtins.readFile ./Cargo.lock);
            pairs = lib.zipLists (lib.take (builtins.length lock - 1) lock) (lib.drop 1 lock);
            hit = lib.findFirst (p: p.fst == ''name = "wasm-bindgen"'') null pairs;
          in
          if hit == null
          then throw "Cargo.lock names no wasm-bindgen crate"
          else lib.removePrefix ''version = "'' (lib.removeSuffix ''"'' hit.snd)
        else null;
      wasmBindgenHash = "sha256-FPgawqOF6+9UP+uM0mE/ASv9YueGX/7VjCWZEJrW+gg=";
      wasm-bindgen-cli = lib.optionalAttrs (wasmBindgenVersion != null) {
        drv = craneLib.buildPackage {
          pname = "wasm-bindgen-cli";
          version = wasmBindgenVersion;
          src = pkgs.fetchFromGitHub {
            owner = "rustwasm";
            repo = "wasm-bindgen";
            # A release tag is its version.
            rev = wasmBindgenVersion;
            hash = wasmBindgenHash;
          };
          # Upstream ships no lockfile; this one was generated for the tag
          # (`cargo generate-lockfile` in its source) and pins the CLI's
          # dependencies: regenerate it when the version changes.
          cargoLock = ./nixie-wasm/wasm-bindgen-cli.Cargo.lock;
          cargoExtraArgs = "--package wasm-bindgen-cli";
          doCheck = false;
        };
      };

      # `nixie-tla`, statically linked against musl: the one binary a release
      # asset serves (`just tla-release`), to run on any Linux outside any
      # shell – a project that holds its machines to a model's state graph
      # dumps it with `nixie-tla check --engine=explicit --dump=…`, and pins
      # the build by `nixie-tla --version`. The toolchain is the host's, given
      # the musl target's standard library; mimalloc's C is compiled and the
      # binary linked by the musl `gcc` of `pkgsMusl` (cached; its `clang`
      # would be built from source). From scratch: the artifacts of the other
      # packages are for another target.
      muslRustToolchain = pkgs.rust-bin.stable."1.100.0".default.override {
        extensions = [
          "rust-src"
          "clippy"
          "llvm-tools-preview"
        ];
        targets = ["x86_64-unknown-linux-musl"];
      };
      craneLibMusl = (crane.mkLib pkgs).overrideToolchain muslRustToolchain;
      muslCc = pkgs.pkgsMusl.stdenv.cc;
      nixie-tla =
        if cargoLockExists
        then
          craneLibMusl.buildPackage {
            inherit src;
            pname = "nixie-tla";
            version = "0.4.8";
            strictDeps = true;
            cargoBuildCommand = "cargo build --release --package nixie-tla-check --bin nixie-tla --target x86_64-unknown-linux-musl";
            # The binary is under `target/<triple>/release` with `--target`.
            installCargoPackage = false;
            installPhase = ''
              runHook preInstall
              mkdir -p $out/bin
              cp target/x86_64-unknown-linux-musl/release/nixie-tla $out/bin/
              runHook postInstall
            '';
            doCheck = false;
            nativeBuildInputs = [muslCc];
            CC_x86_64_unknown_linux_musl = "${muslCc}/bin/gcc";
            AR_x86_64_unknown_linux_musl = "${muslCc}/bin/ar";
            CARGO_TARGET_X86_64_UNKNOWN_LINUX_MUSL_LINKER = "${muslCc}/bin/gcc";
          }
        else null;

      workspaceChecks = lib.optionalAttrs cargoLockExists {
        workspace-fmt = craneLib.cargoFmt {
          inherit src;
          pname = "nixie";
          version = "0.4.8";
        };

        workspace-audit = craneLib.cargoAudit {
          inherit src advisory-db;
          pname = "nixie";
          version = "0.4.8";
        };

        workspace-deny = craneLib.cargoDeny {
          inherit src;
          pname = "nixie";
          version = "0.4.8";
        };
      };
    in {
      packages =
        (lib.optionalAttrs cargoLockExists {
          default = nixie-cli;
          inherit nixie-cli nixie-tla;
        })
        // (lib.optionalAttrs (wasmBindgenVersion != null) {
          wasm-bindgen-cli = wasm-bindgen-cli.drv;
        });

      apps = lib.optionalAttrs cargoLockExists {
        default = flake-utils.lib.mkApp {
          drv = nixie-cli;
          name = "nixie";
        };
      };

      checks = workspaceChecks;

      formatter = pkgs.nixfmt;

      devShells.default = craneLib.devShell {
        checks = workspaceChecks;

        shellHook = ''
          export PATH="${nightlyRustfmt}/bin:$PATH"
          if git rev-parse --show-toplevel >/dev/null 2>&1; then
            export NIXIE_REPO_ROOT="$(git rev-parse --show-toplevel)"
          else
            export NIXIE_REPO_ROOT="$PWD"
          fi
          export NIXIE_FUZZ_TOOLCHAIN_BIN="${fuzzRustToolchain}/bin"
          export NIXIE_SCCACHE_CACHE_HOME="''${NIXIE_SCCACHE_CACHE_HOME:-$HOME/.cache/nixie}"

          case "''${TMPDIR:-}" in
            ""|/tmp/nix-shell.*)
              export TMPDIR=/tmp
              ;;
          esac

          export SCCACHE_DIR="$NIXIE_SCCACHE_CACHE_HOME/sccache"
          export SCCACHE_SERVER_UDS="$NIXIE_SCCACHE_CACHE_HOME/nixie-sccache.sock"
          export SCCACHE_CACHE_SIZE="5G"
          # The cargo-slot shim enables sccache for the dependencies of a leased build
          # on its own; NIXIE_USE_SCCACHE=0 opts out of that. The opt-in below wraps
          # every other build as well (fuzz/, and a gate that builds outside the pool).
          case "''${NIXIE_USE_SCCACHE:-}" in
            1|true|yes)
              export RUSTC_WRAPPER="${pkgs.sccache}/bin/sccache"
              ;;
            *)
              unset RUSTC_WRAPPER
              ;;
          esac

          ${lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
            # Cargo builds lease one of two shared build-dir slots (ADR 0033), so the
            # checkouts of this repository share what they compile; NIXIE_CARGO_SLOTS=0
            # builds in ./target without the pool. The scheduler needs Linux procfs,
            # so other hosts build without it.
            export PATH="$NIXIE_REPO_ROOT/scripts/cargo-slot:$PATH"
          ''}
        '';

        packages = [
          pkgs.pkg-config
          pkgs.rust-analyzer
          pkgs.cargo-edit
          pkgs.cargo-fuzz
          pkgs.cargo-watch
          pkgs.cargo-nextest
          pkgs.cargo-deny
          pkgs.cargo-audit
          pkgs.cargo-machete
          pkgs.sccache
          pkgs.just
          # The slot pool's tools: flock, pgrep.
          pkgs.util-linux
          pkgs.procps
          emrep.packages.${system}.emrep
          wasm-bindgen-cli.drv
          pkgs.wasm-pack
          pkgs.binaryen
          pkgs.wasmtime
          pkgs.python3
          pkgs.bash
          pkgs.git
          pkgs.jq
          pkgs.ripgrep
          pkgs.coreutils
          pkgs.llvmPackages.llvm
          pkgs.cargo-flamegraph
          pkgs.flamegraph
          pkgs.inferno
          pkgs.time
          pkgs.hyperfine
        ]
        ++ lib.optionals pkgs.stdenv.isLinux [
          pkgs.perf
          pkgs.heaptrack
        ];
      };

      # Debugging/forensics shell: Miri interpreter plus gdb. Miri pinpoints
      # UB and out-of-bounds writes in the unsafe arena code with an exact
      # stack trace (catching the header-corruption class of bug at the write
      # site instead of from post-hoc dumps); gdb covers the cases Miri cannot
      # run (FFI, threads beyond its model) and native-code inspection.
      # Usage (the Miri nightly is already first on PATH inside the shell):
      #   nix develop .#debug
      #   cargo miri test -p nixie-sat --test elimination_soundness_regressions
      #   gdb --args ./target/debug/<bin>
      devShells.debug = pkgs.mkShell {
        name = "nixie-debug";

        shellHook = ''
          # Put the Miri-capable nightly first so plain `cargo` inside this
          # shell targets it; `cargo miri` requires a nightly driver.
          export PATH="${miriToolchain}/bin:$PATH"
          export NIXIE_REPO_ROOT="$PWD"

          # Deterministic Miri output (diffable between runs).
          export MIRIFLAGS="-Zmiri-seed=42"

          echo "nixie debug shell: cargo miri / gdb available"
          echo "  MIRIFLAGS='$MIRIFLAGS'"
        '';

        packages =
          [
            miriToolchain
            pkgs.gdb
            pkgs.lldb
            pkgs.python3
            pkgs.bash
            pkgs.git
            pkgs.coreutils
          ]
          ++ lib.optionals pkgs.stdenv.isLinux [
            pkgs.perf
          ];
      };
    });
}
