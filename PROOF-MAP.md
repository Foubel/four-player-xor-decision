# Paper and formal statements

Read [Theorem 1](article/Decision4.pdf) alongside [Main.lean](Xor4/Main.lean) and [Bits.lean](Bits.lean). The file [Checks.lean](Checks.lean) prints definitions, theorem types and transitive axiom dependencies. Names in the first table are relative to `Xor4`. The paper and Lean sometimes take different routes to the same statement.

## Game and algebra

| Paper | Formal anchors | What to check |
|---|---|---|
| §1, Theorem 1 | [Main](Xor4/Main.lean) `win`, `outcomes`, `commutingValue`, `finite_dimension`, `four_player` | The supremum ranges over complete complex spaces. Every question has a projective measurement. The law on a nonempty finite clause set has strictly positive weights summing to one. |
| §1, tensor value | [TensorValue](Xor4/TensorValue.lean) `tensorValue`, `tensor_supremum` and [Certificate](Xor4/Certificate.lean) `certificate` | Distinguish the tensor supremum from actual perfect finite-dimensional play. The latter is constructed. |
| §1, binary convention | [Bridge](Bridge.lean) `BinaryBridge.Cancels`, `Refutation`, `alternating_exact_iff`, `binary_score`, `refutation_iff`, `lattice_iff` in that namespace | Each reader deletes equal adjacent pairs independently. All use one ordered list of rows. The target sum is one modulo two. [Decision4](Decision4.lean) `Bits.binary_no_refutation` connects the bit answer to this test. |
| §2, identifications | [Partitions](Xor4/Partitions.lean), [Contraction](Xor4/Contraction.lean), [Full](Xor4/Full.lean), [Relations](Xor4/Relations.lean) | The subgroup argument handles disconnected joins by induction. Connectivity enters local lemmas only. |
| §2 and Appendix A, commutators | [Colour](Xor4/Colour.lean), [Intersection](Xor4/Intersection.lean), [Original](Xor4/Original.lean) `lemma_two`, [Bridge](Bridge.lean) `lemma_two_eq` | The equality assumes identification kernels, normality and full triple join. Normality gives the reverse inclusion. |
| §2, Theorem 2 for four players | [Relations](Xor4/Relations.lean) `integral_lifting`, [Main](Xor4/Main.lean) `four_lattices`, `valid_lattice` | An exact word has all the prescribed **signed integer multiplicities**. The projections of the original word need not be retained. |
| §3, effective test | [Cells](Xor4/Cells.lean), [Collect](Xor4/Collect.lean), [Central](Xor4/Central.lean), [Runner](Xor4/Runner.lean), [Main](Xor4/Main.lean) `decision` | Class-two coordinates, integer kernels and equality to the first Boolean. [Torsion](Xor4/Torsion.lean) `margin_sandwich` and `odd_margin` explain the role of two. |
| §4, necessity and attainment | [Quantum](Xor4/Quantum.lean) `Quantum.Commuting.ordered_gap`, `Quantum.clock_unitary`, `Quantum.projective_strategy`, [Criterion](Xor4/Criterion.lean) `perfect_iff_valid` | The gap excludes a supremum of one even without assuming attainment. The construction uses a finite character and synchronized auxiliary registers. |
| §4 and Appendix B, finite witnesses | [Refined](Xor4/Refined.lean) `short_resources_iff`, [Certificate](Xor4/Certificate.lean) `certificate` | On tables indexed by `Fin (n+1)`, `Point.volume n` is the paper's binomial coefficient for **n+1** clauses. The logarithm of the dimension is bounded. |
| §6, communication and bias | [Communication](Xor4/Communication.lean) `Communication.Talk`, `Communication.Interactive`, [Main](Xor4/Main.lean) `interactive_valid`, [BiasCriterion](Xor4/BiasCriterion.lean) `linear_cost_of_failure`, `binary_bias_iff` | One budget for every public length. Deterministic interactive communication computes a single target sum. A leaf may use one player's private input. |

## Algorithm and bound

| Paper §5 and Appendix C.2 | Formal entry | Scope |
|---|---|---|
| Two modular kernels | [ByModulus](Xor4/ByModulus.lean), [ModFast](Xor4/ModFast.lean), [Reduction](Bits/Reduction.lean) | The bounded-residue procedure agrees with the modular reference. |
| Pivot and rows (§5 and C.2) | [Kernel](Bits/Kernel.lean) `Bits.Kernel.tick_halves`, `pivot_spec`, `rows_spec` | Bounded Euclidean iteration, also for composite moduli. |
| Encoding and parsing | [Encoding](Bits/Encoding.lean), [CheckInput](Bits/CheckInput.lean), [Decision](Bits/Decision.lean) | The input contains four labels and one residue per clause. Its header specifies field width. The law is absent. Invalid strings are rejected. The program also permits the trivial modulus one. |
| Machine and bit costs (C.2) | [Model](Bits/Model.lean), [Time](Bits/Time.lean), [Storage](Bits/Storage.lean), [FiniteWires](Bits/FiniteWires.lean), [Probes](Bits/Probes.lean) | Fixed syntax, heap, charged control and transfer, trace, generated arithmetic, encoded wires and a serial gate reader. |
| All inputs | [BinaryIO](Bits/BinaryIO.lean) `Bits.BinaryIO.language` | The answer is true exactly for encodings of games admitting perfect finite-dimensional play. The bound holds even on malformed inputs. |
| End-to-end statement | [Bits](Bits.lean) `Bits.four_player_bit_decision` | Both reference answers agree, with all quantum, lattice, communication and witness conclusions and both length bounds. |

## Relation to the questions of Tang et al.

The comparison in §3 is a paper corollary. It combines `Xor4.four_lattices`, the parity argument in `Bridge.lean` and the two-torsion calculation in [Torsion](Xor4/Torsion.lean) with the definitions of the two parity spaces in Tang et al. The quotient isomorphism, target count and translation into their Magnus coordinates are not additional Lean declarations. The four-player theorem imposes no bound on alphabet size. In the Cayley family of Tang et al. the number of players equals the group order.

## Verification boundary (§7)

The POVM dilation (§4), alternate Hermite complexity argument (Appendix C.1), illustrative tables (§3), historical comparisons and uniform Turing simulation (Appendix C.3) are paper arguments. No certification of the Python programs, compilation to native code or runtime of the strategy construction is claimed.
