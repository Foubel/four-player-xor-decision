#!/usr/bin/env bash
# Run from the root of the distribution. No network access.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
python3 --version
python3 -B -S Controles-quantiques.py
cd code
python3 -B -c "import sympy,mpmath; print('SymPy',sympy.__version__,'mpmath',mpmath.__version__)"
python3 -B -m unittest -v test_xor4 test_modular
python3 -B -S Magnus.py
python3 -B scan_permutations.py | diff -u examples/permutation-summary.json -
for sample in examples/*.proof.json; do
    question="${sample%.proof.json}.json"
    echo "Verifying $sample"
    python3 -B -S verify.py "$question" "$sample"
    python3 -B -S modular.py "$question"
done
echo 'Finished all checks.'
