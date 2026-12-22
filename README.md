# Deciding perfect four-player XOR games

Contributed by Fouad Belhia

[Paper](article/Decision4.pdf) · [TeX](article/Decision4.tex) · [Proof map](PROOF-MAP.md) · [Verification](VERIFICATION.md) · [AI disclosure](AI.md)

Given a finite table of XOR clauses with one question for each of four players, can commuting measurements win with probability arbitrarily close to one? **The answer is decidable in polynomial time.** In every positive instance a perfect finite-dimensional tensor-product strategy exists. This resolves the four-player case of the question following [Bene Watts and Helton, Theorem 2.7](https://arxiv.org/pdf/2010.16290v2#page=14).

The key step is an integral lifting theorem. Keeping pairwise commutators in each player's free group suffices to recover the signed clause counts of all simultaneous cancellations, even for disconnected question projections. The test also works for sums of four answers modulo a binary-encoded integer.

There is a communication interpretation. The game admits a perfect strategy exactly when the players can compute the sum of the targets modulo the game's modulus with a fixed budget of classical bits, however many rounds they play. The protocol is deterministic and the number of rounds is public.

Fouad Belhia reports using OpenAI Codex (GPT-6.3 Astra) as the primary tool for this work. Codex developed the mathematical argument, manuscript, software and Lean proofs under the contributor's direction. [AI.md](AI.md) describes the contributor's role and the limits of human review.

## Try two examples

From the repository root with Python 3.11 or later, run

```sh
python3 -B -S code/modular.py code/examples/klein.json
python3 -B -S code/modular.py code/examples/cyclic.json
```

The Klein instance passes and the cyclic instance fails. Both have an integral margin obstruction to the scalar phase test. The [example guide](code/README.md) explains the distinction, the input format and certificate verification.

## Check the mathematical claims

Use Linux, Git and elan with the [pinned Lean toolchain](lean-toolchain). Keep the Lake manifest. Initial setup fetches dependencies. Verify the untouched sources first.

```sh
sha256sum --quiet -c SHA256SUMS
lean --version
lake exe cache get $(cat verification/mathlib-targets.txt)
lake build
lake env lean Checks.lean
```

The default target [Decision4](Decision4.lean) imports both [Bits](Bits.lean) and [Bridge](Bridge.lean). The [verification guide](VERIFICATION.md) documents the clean build used here, the printed axioms, seven Lean tests and optional proof replay with three checkers. It also explains how to work with an existing Mathlib installation.

- [Theorem 1](Xor4/Main.lean) relates the commuting supremum, perfect finite-dimensional play, the lattice criterion and the protocol.
- [The binary decision theorem](Bits.lean) connects a single program to the game and explicit polynomial cost. [All bit strings](Bits/BinaryIO.lean) are covered, including invalid encodings.
- [The final bridge](Decision4.lean) identifies acceptance for binary targets with the absence of a word refutation in the original involution convention.

Section 5 states the polynomial cost bound proved in Lean for an explicit bit-cost RAM. Appendix C.2 gives the accounting. The Turing machine simulation in Appendix C.3 is a paper proof. The formal model uses projective measurements. Section 4 gives a separate dilation argument. The dimension bound concerns existence. The program returns a bit.

## Run the Python tests and rebuild the paper

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r code/requirements.txt
bash tests.sh
bash paper.sh
```

Python implements separate exact reference algorithms. The formal time bound applies to the Lean-defined machine. The paper builds with pdfLaTeX. The bibliography is included in the source.

## Licenses

Original code, scripts, examples and repository documentation are under [Apache 2.0](LICENSE). The manuscript, its TeX source and PDF are under [CC BY 4.0](article/LICENSE.txt). See [NOTICE](NOTICE) for reuse and external dependencies.
