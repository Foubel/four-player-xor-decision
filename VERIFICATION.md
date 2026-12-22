# Reproducing the verification

Start from an extracted source release on Linux. All shell examples run at its root. Use Git, Bash, GNU coreutils, CPython 3.11 or later with LZMA support and Lean 4.35.0. The optional export route also uses Linux memory-backed files. Allow several GiB for Lean and the checkers in addition to the upstream libraries.

## Inputs

```sh
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c verification/inputs.sha256
lean --version
lake --version
```

The first manifest covers the distribution except itself. The second covers the 86 inputs copied to the clean Lean run. [Tool hashes](verification/tools.sha256) identify the Linux binaries used for the reported run. Differently built binaries may have different hashes. Use [the manifest](lake-manifest.json) as supplied. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The cache targets are the direct Mathlib imports. The ordinary Lake instructions are in the [README](README.md).

## Clean source build and independent replay

The reference run used a new project directory and freshly checked out dependency sources. Only compiled **upstream** libraries were reused. The script checks the Git revision of each upstream repository. It trusts those installed library artifacts, as with a Mathlib cache. No project build products are supplied.

Choose a matching Mathlib checkout including its Lake dependencies and populated library directories. After the cache step in the README, the local Mathlib package can usually be used to prepare a separate checkout. Lake may keep transitive packages as siblings. The layout required here is `$MATHLIB/.lake/packages/<name>` for each dependency. To use the ordinary flat Lake layout as well, run the following in a fresh source copy after the cache step.

```sh
MATHLIB="$PWD/.lake/packages/mathlib"
mkdir -p "$MATHLIB/.lake/packages"
for p in plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries Cli; do
  test -e "$MATHLIB/.lake/packages/$p" || ln -s "$PWD/.lake/packages/$p" "$MATHLIB/.lake/packages/$p"
done
```

Alternatively set `MATHLIB` to an existing matching tree in that layout. Ensure `leanexport`, `leanchecker`, `con-ron` and `nanoda_bin` from the matching distribution are on PATH. Use a fresh destination each time.

```sh
set -e
work=$(mktemp -d)
bash rebuild.sh "$MATHLIB" "$work/build" "$work/logs"
cat "$work/logs/replay.log"
python3 -B verification/check.py "$work/logs/checks.log"
```

[rebuild.sh](rebuild.sh) invokes [clean.py](clean.py) through `lake env`. It compiles 73 local modules in dependency order, evaluates [Checks](Checks.lean), runs all seven test files, checks input hashes, then invokes [replay.py](replay.py). Keep the upstream checkout intact during this process. No network operation is needed for this route after setup. Logs may contain local paths. The compressed export is written to `$work/logs/terms/final.ndjson.xz`. Export hashes identify a particular serialization, which can vary across environments.

## Inspect or replay an existing build

```sh
set -e
mkdir -p runs
lake env lean Checks.lean > runs/checks.log
python3 -B verification/check.py runs/checks.log
for test in *Tests.lean; do lake env lean "$test"; done
lake env python3 -B replay.py decision --mod Decision4 \
  --thm $(awk '$1=="#print" && $2=="axioms" {print $3}' Checks.lean) \
  --log runs/replay --jobs 2 --xz
```

Each checker reads the same export containing the dependencies of 88 named roots. Lean uses `leanchecker --from-export`, Con-Ron uses `--verified`, and Nanoda is configured to reject axioms outside `propext`, `Classical.choice` and `Quot.sound`. The script checks exits, acceptance markers and the set of theorem names printed by Nanoda. Compare [definitions and axioms](verification/checks.log) and [the run summary](verification/result.txt). Separate kernels still share an exporter and formal statement. The [proof map](PROOF-MAP.md) identifies what needs semantic review.

## Other checks

The Python tests also run the exact phase and clock checks in `Controles-quantiques.py`. Some comments and diagnostic messages are in French. See [the example documentation](code/README.md) for the modular and integral variants. Rebuild the paper with TeX Live including Latin Modern, AMS, mathtools, geometry, fancyhdr, lastpage, titlesec, microtype, xurl, enumitem, needspace, pdfpages, adjustbox, bookmark and hyperref. [paper.sh](paper.sh) runs three passes with shell escape disabled. PDF bytes can vary with TeX versions.
