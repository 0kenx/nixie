#!/usr/bin/env python3
"""Make a dumped TLA+ query replayable in the `nixie` CLI.

`NIXIE_TLA_DUMP_QUERY=<dir>` writes each query as SMT-LIB text, but the
datatypes the TLA+ encoder names – a record `|@tla{@fterm:Int,@ffrom:Str}|`,
a variant `@tlav{Vote:@tla{…}|RequestVote:@tla{…}}` – have no SMT-LIB
spelling (bars and braces in a symbol), and the dump carries no
`declare-datatype`. This renames them (`R1`, `R2`, … and `V`), rewrites the
terms to the constructors, and adds the declarations the terms use: a record
is one constructor with the selectors `@f<field>`, in the order the name
lists them; a variant is one constructor per tag, `@v_<tag>`, each with the
payload selector `@vp`.

    python3 bench/tla_apalache_parity/tools/replay_dump.py d1_j1.smt2 out.smt2
    target/release/examples/qprofile out.smt2
"""
import re
import sys


def sort_spelling(sort: str) -> str:
    """The SMT-LIB spelling of a sort as the TLA+ encoder names it."""
    return {"Str": "String"}.get(sort, sort)


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    text = open(sys.argv[1]).read()

    # A record's name, with its bars; `body` is the comma-separated
    # `field:sort` list.
    records = sorted(set(re.findall(r"\|@tla\{[^|]*\}\|", text)))
    sort_of = {}
    decls = []
    for i, r in enumerate(records):
        name = f"R{i + 1}"
        body = r[len("|@tla{") : -len("}|")]
        # The field is spelled as its selector (`@ffrom`), its sort as the
        # encoder writes it (`Str` is SMT-LIB's `String`).
        args = " ".join(
            f"({f.split(':')[0]} {sort_spelling(f.split(':', 1)[1])})"
            for f in body.split(",")
        )
        decls.append(f"(declare-datatype {name} (({name}_mk {args})))")
        sort_of[body] = name

    # A variant's name, by brace matching from each `@tlav{`.
    variants = []
    for m in re.finditer(r"@tlav\{", text):
        depth, i = 0, m.start()
        while i < len(text):
            if text[i] == "{":
                depth += 1
            elif text[i] == "}":
                depth -= 1
                if depth == 0:
                    break
            i += 1
        name = text[m.start() : i + 1]
        if name not in variants:
            variants.append(name)
    variants.sort(key=len, reverse=True)
    for v in variants:
        ctors = []
        for tag_payload in re.split(r"\|(?=[A-Za-z_])", v[len("@tlav{") : -1]):
            tag, payload = tag_payload.split(":", 1)
            ctors.append(f"(@v_{tag} (@vp {sort_of[payload[len('@tla{'):-1]]}))")
        decls.append(f"(declare-datatype V ({' '.join(ctors)}))")
        text = text.replace(v, "V")

    # The terms: a record constructor application becomes `<sort>_mk`.
    # The longest names first, so a name containing another is replaced
    # whole.
    for r in sorted(records, key=len, reverse=True):
        body = r[len("|@tla{") : -len("}|")]
        text = re.sub(re.escape(r) + r"(?=\s)", sort_of[body] + "_mk", text)
    # A record's sort position: `(Set |@tla{…}|)`, `(Array … |@tla{…}|)`.
    for r in records:
        body = r[len("|@tla{") : -len("}|")]
        text = re.sub(re.escape(r), sort_of[body], text)

    out = []
    placed = False
    for line in text.split("\n"):
        if not placed and line.startswith("(declare-fun"):
            out.extend(decls)
            placed = True
        out.append(line)
    open(sys.argv[2], "w").write("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
