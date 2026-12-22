# AI use and contributor roles

Fouad Belhia reports using OpenAI Codex (GPT-6.3 Astra) as the primary tool for this work. A data engineer exploring the use of AI in mathematical research, he directed the investigation, selected the four-player decision problem for detailed study, requested attempts at refutation and formal verification, and directed preparation for release. His understanding of the mathematical arguments is limited. He has not independently verified the proofs and does not claim to have devised the construction.

Codex developed the mathematical approach and proofs, searched for counterexamples and prior work, drafted and revised the manuscript, and wrote the Lean formalization, reference algorithms, tests and verification scripts. The development uses Lean 4 and Mathlib. The Python examples use the standard library and, for the integral computations, SymPy.

Fouad Belhia also used Anthropic's Claude to help check the arguments. Neither AI review nor machine verification constitutes independent human peer review. The formal checks cover the encoded statements and their proof dependencies. Assessing the interpretation of those statements and the priority of the result requires separate judgment.
