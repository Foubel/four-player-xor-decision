# Exact four-reader test and certificates

This directory decides the finite-phase condition for **exactly four readers**.
The default computation keeps all letters and all labelled columns. A pointed
calculation and an independent integer Magnus calculation check the result.

The program computes the integer margin kernel $K$ and the lattice
$\mathcal O$ of exponent vectors of words that cancel in all four free groups.
It uses the equality $\mathcal O=\mathcal O_2$ proved in
[Section 2](../article/Decision4.pdf). The software checks the degree-two algebra.
The equality with free cancellation is the mathematical input.

## Reproduce the checks

Run the commands from this directory. The tested environment used CPython
3.12.14, SymPy 1.14.0 and mpmath 1.3.0. Python 3.10 or later is required.
Install the pinned packages in an environment of your choice if needed.

```sh
python3 -m pip install -r requirements.txt
python3 -B -m unittest -v test_xor4
python3 -B -S Magnus.py
python3 -B scan_permutations.py | diff -u examples/permutation-summary.json -
```

The first command after installation runs 17 deterministic tests, including the
full permutation scan. The last command prints any differences from its saved
summary. The standalone Magnus demo and the certificate verifier use only the
standard library. The
`-S` flag disables site packages to demonstrate that independence. No command
after installation needs network access.

## Modular variant

Run the following from this directory without installing packages.

```sh
python3 -B -S modular.py examples/klein.json
python3 -B -S modular.py examples/cyclic.json
python3 -B -m unittest -v test_modular
```

The field `perfect` is the decision. For the Klein table it is true and for
the cyclic table it is false. The auxiliary integers `s` and `u` clear the
two integral images and `m` is the working modulus. This implementation
uses instance-dependent minors. The charged Lean program uses the uniform
modulus from Section 5. They implement the same criterion by different routes.
The modular tests include comparisons with the integer implementation when
SymPy is available. The root script `bash tests.sh` runs both suites.

## Decide and verify an instance

```sh
python3 -B Decide4.py examples/klein.json --check --certificate klein-proof.json
python3 -B -S verify.py examples/klein.json klein-proof.json
python3 -B Decide4.py examples/isolated.json --base 8 --check
python3 -B -S verify.py examples/cyclic.json examples/cyclic.proof.json
```

With no input, `Decide4.py` runs five small demonstrations. With an input, it
prints a JSON decision to standard output. The optional certificate is verified
before being written. The verifier exits with status 2 on invalid evidence.
A verified negative decision is a successful verification and exits with status 0.

Each input has a nonempty array of labelled clauses. Each clause contains
exactly four integer or string questions. Question alphabets are separate by
reader. Repeated clauses retain distinct coordinates. Integer `1` and string
`"1"` are distinct. Targets are signed integers, one per clause. The optional
integer `mod` defaults to 2 and must be at least 2.

```json
{
  "questions": [[0, "a", "0", 42], [0, "a", "0", 42]],
  "targets": [-2, 1],
  "mod": 4
}
```

For modulus $r$ the target on column $e$ is $\exp(2\pi i\,t_e/r)$.

| Field | Meaning |
|---|---|
| `K_rank` | Rank of the integral kernel of the full letter margins |
| `K_over_O_size` | Index $[K:\mathcal O]$, a power of two |
| `scalar_phase_factorization` | $t$ annihilates $K$ modulo $r$, equivalently the target is a product of four local scalar phases |
| `perfect` | $t$ annihilates $\mathcal O$ modulo $r$, the ordered-relation phase criterion |
| `O_basis` | Basis of $\mathcal O$, one exponent vector per outer list entry |
| `obstruction` | When `perfect` is false, a basis vector $u$ with $t\cdot u\ne0\bmod r$ |

The criterion concerns exact feasibility. The program does not compute an
optimal success probability. Its obstruction is a lattice vector with a
compressed class-two word. The proof of the four-reader theorem ensures the
existence of a freely cancelling representative with the same exponents.

By default the second kernel uses all letters. With `--base b`, where $b$ is
a zero-based column index, the four letters in column $b$ are set to the
identity in their respective groups. The first kernel always uses the full
margins. The option `--check` compares the complete integral column lattices
in the two models by column Hermite normal form. It also compares them to
Magnus jets pointed at column zero. With no specified base the pointed
comparison uses column zero. Equal ranks or equal indices alone would be
insufficient.

The Python API retains `networks(E)`, `decide(questions, targets, mod=2)` and
`Magnus.reseaux(E, s)`. For many target vectors on a fixed support,
`analyze(E, base=None)` returns an object whose `decision(targets, mod)` and
`certificate(targets, mod)` reuse the same integer calculations.

## The two integral kernels

Let $n$ be the number of columns. All pairs of column indices are in increasing
order. Within each reader, letters are ordered by first occurrence in the input,
with a pointed letter removed only after establishing that order.

1. Form the incidence matrix $M$ with a row for every active letter of every
   reader. The columns of the $n\times k$ matrix $K$ are an integral basis of
   $\ker M$, obtained from the right transformation in a Smith decomposition.
2. For each reader and each ordered coordinate $x<y$ of distinct active
   letters, let $B(e,f)$ be the indicator that column $e$ reads $x$ and column
   $f$ reads $y$. Stack these coordinates. For $e<f$ form the following
   matrices, omitting pairs containing the base column in the pointed model.

$$
 C_{ef}=B(e,f)-B(f,e),\qquad
 Q_{ef,j}=K_{ej}K_{fj},\qquad
 D_j=\sum_{e<f}B(e,f)Q_{ef,j}.
$$

Here $C_{ef}$ and $D_j$ denote columns. In a class-two free group the ordered
counts of concatenated words add with the bilinear cross term. The word
$w_j=\prod_e e^{K_{ej}}$ in input order has zero first coordinates in every
reader and has ordered counts $D_j$. A product of powers of these words with
coefficient vector $a$ therefore has counts $Da$. A basic commutator
$[e,f]=efe^{-1}f^{-1}$ contributes $C_{ef}$. All possible changes at fixed
exponents are integral sums of the commutator columns. Consequently

$$
 \mathcal O=K T,\qquad
 T=\operatorname{pr}_a\ker_{\mathbb Z}[\,D\mid-C\,].
$$

The implementation checks both Smith decompositions over the integers. It
short-circuits the second computation if $k=0$ or there are no ordered
coordinates. Zero margins give $2D=CQ$, since the symmetric sum of the two
orders of each pair vanishes. Thus $2\mathbb Z^k\subseteq T$.

Only **after** computing the second integral kernel do we reduce the
projected generators of $T$ modulo two. For a lift $Dh=Cz$, subtracting
$(2v,Qv)$ reduces $h$ modulo two while preserving the equation. Binary
elimination with these integer lifts yields a triangular basis $H$ and a
matrix $Z$ such that $DH=CZ$. The solver also compares the Hermite normal
form of $H$ with that of the original projected kernel. The published basis
is $KH$. The Klein example shows why solving the second kernel over a field
can lose the obstruction.

## What the proof file certifies

`verify.py` uses exact Python integers, prefix counts and fraction-free
elimination on the margin matrix. It imports neither solver. The certificate
format is `four-reader-lattices-v1`. The arrays `K_columns`, `H_columns` and
`correction_columns` contain columns. The arrays `K_left_inverse` and
`weights` contain rows. The coordinate order is the one defined above.

* **Full margin kernel.** The verifier checks $MK=0$, the rational dimension
  of the kernel and an integer left inverse of $K$. This proves that the
  columns span every integral kernel vector.
* **Every reported column is admissible.** The verifier recomputes $D$ by a
  running count of earlier occurrences and checks $DH=CZ$. For column $j$,
  an explicit class-two word is $\prod_i w_i^{H_{ij}}$ followed by
  $\prod_{e<f}[e,f]^{-Z_{ef,j}}$. The tests replay these words using Magnus
  polynomials with both orders of each letter pair and all diagonal terms.
* **No missing columns.** A pivot column of $H$ has diagonal entry one, zero
  at every other pivot and possible binary entries below it at nonpivots.
  Each nonpivot column $i$ is $2e_i$. Membership of $a$ in $H\mathbb Z^k$
  is equivalent to evenness of
  $\ell_i(a)=a_i-\sum_{j\ {\rm pivot}}H_{ij}a_j$ for every nonpivot $i$.
  For each such $i$, in increasing order, the proof gives a row $\alpha_i$
  and an even common denominator $m$ with

$$
 \alpha_i C=0\pmod m,\qquad
 \alpha_i D=(m/2)\ell_i\pmod m.
$$

These identities force $\ell_i(a)$ to be even whenever $Da=Cz$. The
inclusions together establish the exact lattice and its index. The verifier
then recomputes every decision field, including the obstruction if present.
The denominator $m$ of this evidence is independent of the target modulus $r$.

For completeness, the solver gets the dual rows from the same Smith data.
Write $U[\,D\mid-C\,]W=S$ with $S$ diagonal and set $v=(\ell_i,0)W$.
The entries of $v$ beyond the last pivot are even because the trailing
columns of $W$ span the integral kernel. Set $y_j=v_j/(2 S_{jj})$ at
pivots and zero elsewhere. Then $yU[\,D\mid-C\,]$ equals $(\ell_i,0)/2$
modulo integer rows. Clearing denominators gives the displayed dual test.
The verifier needs only the resulting congruences.

When scalar factorization holds, `scalar_lift` gives an additional constructive
witness. It lists a multiple $q$ of $r$ and the exponents of local $q$-th
roots in the row order of $M$. The verifier checks each original clause,
including duplicates, by $M^\mathsf{T}\lambda=(q/r)t\bmod q$. The supplied
extension need not be minimal. Local signs can fail even when local scalar
phases exist. In `phase_extension.json` all questions occur an even number of
times, while the four target signs multiply to $-1$. Fourth roots solve the
equations. In `ternary_extension.json` the target modulus is 3. After
subtracting the first clause, each question difference occurs three times
across the other four clauses. Their target exponents sum to one. The local
modulus must therefore be divisible by 9, and the proof gives ninth roots.

## Checks and reproducible examples

| Input in `examples/` | $k$ | Index | Scalar phases | Ordered criterion |
|---|---:|---:|---|---|
| `klein.json` | 1 | 2 | no | yes |
| `cyclic.json` | 1 | 1 | no | no |
| `duplicates.json` | 1 | 1 | no | no |
| `isolated.json` | 1 | 2 | no | yes |
| `mixed.json` | 2 | 2 | no | no |
| `phase_extension.json` | 0 | 1 | yes | yes |
| `ternary_extension.json` | 0 | 1 | yes | yes |

Each instance has a matching `.proof.json`. The nine-column instance adds an
isolated column to the Klein table. Its new exponent is forced to zero. The
tests check all nine choices of base and the degree-three jet of the mixed
commutator from [Section 3](../article/Decision4.pdf). The lattice
criterion does not assert simultaneous lifting of every individual word on a
disconnected support.

`Magnus.py` multiplies truncated noncommutative integer polynomials and uses
Euclidean operations on words to eliminate the leading degree. It computes
generating families at orders one through the requested order, at most three.
The tests compare their integral column lattices. Order three provides an
extra finite check. The suite also includes all 24 reader orders, 32 seeded
matched-margin tables with mergers and duplicates, two disjoint torsion
components, deliberately corrupted certificates, negative targets and scaled
modulus extensions. The explicit modulo-four Klein witness is evaluated on
all $8!$ orderings of the signed columns.

`scan_permutations.py` covers the family of four positive diagonal columns
and four negative columns given by four permutations of four symbols.
Repeated permutations and repeated tuples are included. Reader reordering,
common left and right composition, and simultaneous inversion preserve the
test of the natural signed vector. Inversion exchanges the two halves and
negates the vector. The script partitions the $24^4=331\,776$ ordered choices
into 62 orbits, with 31 connected orbits having distinct reader permutations.
It checks both coordinate models, the integer proof and the Magnus lattice
through degree three on every representative. Exactly one orbit, the Klein
table with 144 ordered choices, has index two and blocks the natural vector.
All other choices have index one. This count refers only to the stated
permutation family.

## Scope and provenance

This is reference code for small tables. The dense Smith transforms can be
large, and the degree-three Magnus check is intended for small cases. No
runtime bound is claimed for a particular SymPy implementation.
