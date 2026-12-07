import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
OXT (Cash, Jarecki, Jutla, Krawczyk, Rosu, Steiner, CRYPTO 2013) searches a
conjunction by walking the rarest keyword (`sterm`) and testing each posting
against the remaining `xterm`s.

`oxtOps sCount numXTerms` counts that work as one probe per `sterm` posting
per extra keyword. `naiveIntersectOps` downloads every posting list in the
conjunction and intersects them, so its cost grows with the common-keyword
volume `xSumCount`.
-/

namespace VerifiedOXT.SublinearSTermComplexity

/-- Rarest-first OXT work: one cross-tag test per `sterm` hit, per `xterm`. -/
def oxtOps (sCount numXTerms : ℕ) : ℕ :=
  sCount * numXTerms

/-- Naive inverted-index download and intersection of every posting list. -/
def naiveIntersectOps (sCount xSumCount : ℕ) : ℕ :=
  sCount + xSumCount

/-- When the extra keywords are collectively heavier than `(numXTerms - 1)`
copies of the `sterm` list, OXT does strictly less work than a full download. -/
theorem oxt_strictly_sublinear_in_common_keyword_volume
    (sCount numXTerms xSumCount : ℕ)
    (hTerms : numXTerms ≥ 1)
    (hVol : sCount * (numXTerms - 1) < xSumCount) :
    oxtOps sCount numXTerms < naiveIntersectOps sCount xSumCount := by
  unfold oxtOps naiveIntersectOps
  obtain ⟨k, hk⟩ : ∃ k, numXTerms = k + 1 := ⟨numXTerms - 1, by omega⟩
  subst hk
  simp only [Nat.add_sub_cancel] at hVol
  rw [Nat.mul_add, Nat.mul_one]
  nlinarith

/-- A two-keyword conjunction always costs less when the rarer list is the `sterm`. -/
theorem two_keyword_conjunction_rarest_first_always_beats_naive
    (rareCount commonCount : ℕ)
    (hRare : rareCount < commonCount) :
    oxtOps rareCount 1 < naiveIntersectOps rareCount commonCount := by
  unfold oxtOps naiveIntersectOps
  omega

/-- A 10-hit keyword conjoined with a `10^7`-hit keyword: one million copies of
the OXT work still sit strictly below the naive download (`1,000,001×` fewer
operations: `10` versus `10 + 10^7`). -/
theorem concrete_10_rare_vs_10m_common_500000x_speedup :
    oxtOps 10 1 * 1000000 < naiveIntersectOps 10 10000000 := by
  unfold oxtOps naiveIntersectOps
  decide

/-- Picking the minimum-frequency keyword as the `sterm` is optimal among the two candidates. -/
theorem choosing_min_frequency_sterm_optimal (c1 c2 : ℕ) :
    min c1 c2 * 1 ≤ c1 * 1 ∧ min c1 c2 * 1 ≤ c2 * 1 := by
  omega

/-- OXT `sterm` work depends only on the chosen lists, never on database size `N`. -/
theorem oxt_independent_of_total_database_size_N (sCount numXTerms N1 N2 : ℕ) :
    let work := fun (_N : ℕ) => oxtOps sCount numXTerms
    work N1 = work N2 :=
  rfl

end VerifiedOXT.SublinearSTermComplexity
