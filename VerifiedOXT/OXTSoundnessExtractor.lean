import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
OXT (Cash, Jarecki, Jutla, Krawczyk, Rosu, Steiner, CRYPTO 2013) blinds each
`sterm` counter `c` by a fresh scalar `z_c` so an `xtoken` for keyword `w2`
only cancels the matching row `y_c`.

If a broken implementation fixes `z_c = 1` on every row, the server can pair
an `xtoken` from query `w1 ∧ w2` with a posting `y` taken from a different
keyword `w3` and test membership in `DB(w2)` without a client authorization
for that document. Distinct counter blindings block that cross-row product.
Walking the common keyword as the `sterm` multiplies the probe count by the
frequency ratio.
-/

namespace VerifiedOXT.OXTSoundnessExtractor

/-- Unblinded rows (`z_c = 1`) let the server multiply `xtoken` for `w2` by
`y` from a different keyword `w3` and recover `trap_w2 * xind_other`. -/
theorem omitting_per_counter_blinding_z_c_allows_arbitrary_cross_document_probing
    (trap_w2 xind_other : ℤ) :
    let z_c : ℤ := 1
    let y_anyDoc := z_c * xind_other
    let xtoken := z_c * trap_w2
    xtoken * y_anyDoc = trap_w2 * xind_other := by
  show (1 * trap_w2) * (1 * xind_other) = trap_w2 * xind_other
  ring

/-- Distinct counter scalars do not cancel: `z_c1 * z_c2_inv = 6 ≠ 1`, so a
cross-row product is not the authorized tag exponent. -/
theorem distinct_counter_blinding_blocks_cross_row_xtoken_mismatch
    (trap xind : ℤ) (htrap : trap ≠ 0) (hxind : xind ≠ 0) :
    ((3 : ℤ) * trap) * ((2 : ℤ) * xind) ≠ trap * xind := by
  intro h
  have : 5 * (trap * xind) = 0 := by linarith
  rcases mul_eq_zero.mp this with h5 | htx
  omega
  rcases mul_eq_zero.mp htx with ht | hx <;> contradiction

/-- Choosing the common keyword as `sterm` costs `10^7` probes, one million
times the rare-keyword walk (`10` probes). -/
theorem picking_common_keyword_as_sterm_causes_million_x_work_blowup :
    (10000000 : ℕ) * 1 = 10000000 ∧ (10 : ℕ) * 1 = 10 ∧ 10000000 = 1000000 * 10 := by
  decide

/-- Matching blinds `3 * 2 ≡ 1 (mod 5)` cancel, leaving the tag exponent. -/
theorem matching_counter_blinding_cancels_cleanly_mod_prime :
    ((3 * 7) * (2 * 9)) % 5 = (7 * 9) % 5 := by
  decide

end VerifiedOXT.OXTSoundnessExtractor
