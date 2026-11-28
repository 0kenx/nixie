# nixie-testcorpus

The one loader for test inputs. Every test reads its fixtures and corpus
instances through `nixie_testcorpus::{read, read_bytes, read_opt,
read_bytes_opt, require_path}` or the `read_or_skip!` macro, which resolve
the path against the workspace root; there is no other way.

- Specification: [`spec/system/tooling.md`](../spec/system/tooling.md) §4,
  ADR [0019](../spec/ADRs/0019-test-inputs.md).
- Guide: [`agent/memory/guides/corpora.md`](../agent/memory/guides/corpora.md).

A missing external input fails loudly with a `[corpus-missing]` diagnosis
that names the file and the fix; `NIXIE_CORPUS_MISSING=skip` turns that into
a visible `[corpus-skip]` note for a run that deliberately goes without.
Large fixtures are tracked xz-compressed and decompressed on read. The
crate is a test helper and is never shipped.

## License

Apache-2.0.
