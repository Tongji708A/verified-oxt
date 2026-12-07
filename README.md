# Verified OXT Sublinear Conjunctive Searchable Encryption in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-oxt/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-oxt/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Highly-Scalable Searchable Symmetric Encryption with Support for Boolean Queries* by David Cash, Stanislaw Jarecki, Charanjit Jutla, Hugo Krawczyk, Marcel-Cătălin Roşu, and Michael Steiner (33rd Annual Cryptology Conference — CRYPTO 2013, Part I, LNCS 8042, pp. 353–373), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **OXT** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `XTOKEN` Blinding Cancellation (`ObliviousCrossTagCancel.lean`)**: Proves `(z * kwTrap) * (z_inv * xind) = kwTrap * xind` whenever `z * z_inv = 1`, enabling the server to test membership in `XSet` while per-counter `z_c` hides `kwTrap` and `xind` individually!
- **Sublinear Rarest-`sterm` Scaling (`SublinearSTermComplexity.lean`)**: Proves `k * rareCount < rareCount + commonCount` whenever `(k - 1) * rareCount < commonCount` (e.g., querying `"rare_name" ∧ "2026"` with `|DB(w_1)| = 10` and `|DB(w_2)| = 10,000,000` performs **`20` ops instead of `10,000,010`, a `500,000×` speedup**!).
- **Exact Conjunctive Query Completeness (`ConjunctiveSetSoundness.lean`)**: Proves filtering `DB(w_1)` by `XSet` membership yields the exact intersection `DB(w_1) ∩ DB(w_2)`.
- **Unblinded `z_c = 1` Cross-Row Token Replay Attack Counterexample (`OXTSoundnessExtractor.lean`)**: Proves that if the client omits per-row `z_c` (`y_c = xind` and `xtoken = kwTrap`), the server computes `kwTrap * xind` for **arbitrary** documents outside counter `c`, leaking full `DB(w_2)` intersections across unrelated queries!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| OXT's core `XTOKEN / XTAG` exponent cancellation `(z_c · trap_i) · (z_c⁻¹ · xind) = trap_i · xind` verifying `(doc, w_i) ∈ XSet` without revealing `xind` or `trap_i` to the server! | `oxt_blinding_scalar_cancels_to_exact_xtag_exponent`, `blinded_y_c_hides_document_xind`, `blinded_xtoken_hides_xterm_trapdoor`, `multi_xterm_conjunction_shares_same_y_c`, `tset_storage_independent_of_query_arity_k` | [`ObliviousCrossTagCancel.lean`](VerifiedOXT/ObliviousCrossTagCancel.lean) |
| Rarest-keyword `s-term` scheduling `O(|DB(w_1)| · k)` strictly beating full inverted-index intersection `∑_{i=1}^k |DB(w_i)|` when `|DB(w_1)| ≪ |DB(w_2)|`! | `oxt_strictly_sublinear_in_common_keyword_volume`, `two_keyword_conjunction_rarest_first_always_beats_naive`, `concrete_10_rare_vs_10m_common_500000x_speedup`, `choosing_min_frequency_sterm_optimal`, `oxt_independent_of_total_database_size_N` | [`SublinearSTermComplexity.lean`](VerifiedOXT/SublinearSTermComplexity.lean) |
| Exact set-theoretic equivalence `DB(w_1).filter (∀ i ≥ 2, xtag_i ∈ XSet) = ⋂_{i=1}^k DB(w_i)` under collision-free `XTAG` encoding | `two_term_xset_filter_equals_exact_intersection`, `three_term_xset_filter_equals_triple_intersection`, `result_cardinality_bounded_by_sterm_cardinality`, `commutativity_of_sterm_choice_preserves_result_set`, `empty_rare_sterm_terminates_in_zero_xtag_checks` | [`ConjunctiveSetSoundness.lean`](VerifiedOXT/ConjunctiveSetSoundness.lean) |
| Unblinded `z_c = 1` cross-query `XTOKEN` correlation leak counterexample (omitting per-counter blinding scalar `z_c` lets the server test `x_2` across ALL `w_1` candidates and other queries!) | `omitting_per_counter_blinding_z_c_allows_arbitrary_cross_document_probing`, `distinct_counter_blinding_blocks_cross_row_xtoken_mismatch`, `picking_common_keyword_as_sterm_causes_million_x_work_blowup`, `matching_counter_blinding_cancels_cleanly_mod_prime` | [`OXTSoundnessExtractor.lean`](VerifiedOXT/OXTSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Per-Tuple Blinding `z_c = F_z(w_1, c)` Is Mandatory to Stop Arbitrary Cross-Document `XSet` Probing ([`OXTSoundnessExtractor.lean`](VerifiedOXT/OXTSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If the `TSet` stored `xind` encrypted only for the server (`y = xind`) and the client sent raw `g^{K_X(w_2)}`, the server could pair `g^{K_X(w_2)}` against `xind` values harvested from EVERY previous `w_1'` search!
   - **Our Solution**: Multiplying `y_c = xind · z_c⁻¹` by `z_c = F_z(w_1, c)` locks `xtoken[c, i] = g^{z_c · K_X(w_i)}` specifically to counter position `c` of `w_1`; we prove both exact cancellation at `(w_1, c)` AND mismatched-counter non-cancellation `z_c * z_{c'}⁻¹ ≠ 1` when `z_c ≠ z_{c'}`!
2. **Selecting the High-Frequency Keyword as `sterm` Destroys Sublinearity ([`SublinearSTermComplexity.lean`](VerifiedOXT/SublinearSTermComplexity.lean))**:
   - **Open Problem During Verification**: Reversing `(w_rare, w_common)` scans `10^7` rows instead of `10`.
   - **Our Solution**: We prove `min(n_1, n_2) ≤ n_1 ∧ min(n_1, n_2) ≤ n_2` client frequency-table scheduling optimality.

## Scope

This repository mechanizes OXT's `z_c / z_c⁻¹` oblivious cross-tag exponent cancellation, rarest-first sublinear complexity, conjunctive set equivalence, and unblinded cross-counter probing counterexamples.

## Axiom Audit

[`VerifiedOXT/Audit/Axioms.lean`](VerifiedOXT/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedOXT/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_oxt,
  author       = {Xu, Hao},
  title        = {{Verified OXT}: A {Lean~4} Formalization of Oblivious Cross-TagExponent Cancellation, Rarest-First S-Term Sublinear Conjunctive Search, Blinded XTOKEN Hiding, and Naive Full-Posting-Intersection Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-oxt}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Highly-Scalable Searchable Symmetric Encryption with Support for Boolean Queries* by David Cash, Stanislaw Jarecki, Charanjit Jutla, Hugo Krawczyk, Marcel-Cătălin Roşu, and Michael Steiner (33rd Annual Cryptology Conference — CRYPTO 2013, Part I, LNCS 8042, pp. 353–373). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
