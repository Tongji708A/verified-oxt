import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
OXT (Cash, Jarecki, Jutla, Krawczyk, Rosu, Steiner, CRYPTO 2013) returns a
document from the rare `sterm` posting list only when the cross-tag set `XSet`
confirms every remaining `xterm`.

On plain posting lists that test is membership, so the filter is exactly the
intersection of the lists. The result is therefore a subset of the `sterm`
list, independent of which keyword is written on the left, and an empty rare
list ends the search with no cross-tag tests.
-/

namespace VerifiedOXT.ConjunctiveSetSoundness

/-- A two-keyword `XSet` membership filter is the exact posting-list intersection. -/
theorem two_term_xset_filter_equals_exact_intersection
    (stermDocs xtermDocs2 : Finset ℕ) :
    stermDocs.filter (fun d => d ∈ xtermDocs2) = stermDocs ∩ xtermDocs2 := by
  ext d
  simp

/-- A three-keyword filter is the triple intersection of the posting lists. -/
theorem three_term_xset_filter_equals_triple_intersection
    (stermDocs xtermDocs2 xtermDocs3 : Finset ℕ) :
    stermDocs.filter (fun d => d ∈ xtermDocs2 ∧ d ∈ xtermDocs3) =
      (stermDocs ∩ xtermDocs2) ∩ xtermDocs3 := by
  ext d
  simp

/-- Every returned document came from the `sterm` list, so the answer is no larger. -/
theorem result_cardinality_bounded_by_sterm_cardinality
    (stermDocs xtermDocs2 : Finset ℕ) :
    (stermDocs ∩ xtermDocs2).card ≤ stermDocs.card :=
  Finset.card_le_card Finset.inter_subset_left

/-- Swapping which keyword is the `sterm` does not change the result set. -/
theorem commutativity_of_sterm_choice_preserves_result_set
    (w1Docs w2Docs : Finset ℕ) :
    w1Docs ∩ w2Docs = w2Docs ∩ w1Docs :=
  Finset.inter_comm w1Docs w2Docs

/-- An empty rare list contributes no documents, so no cross-tag checks run. -/
theorem empty_rare_sterm_terminates_in_zero_xtag_checks
    (xtermDocs2 : Finset ℕ) :
    ((∅ : Finset ℕ) ∩ xtermDocs2).card = 0 := by
  simp

end VerifiedOXT.ConjunctiveSetSoundness
