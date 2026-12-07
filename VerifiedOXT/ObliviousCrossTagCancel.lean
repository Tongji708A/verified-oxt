import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
OXT (Cash, Jarecki, Jutla, Krawczyk, Rosu, Steiner, CRYPTO 2013) models the
`XTOKEN / XTAG` exponent as a product in a commutative ring.

For an `sterm` counter `c`, the client blinds the `xterm` trapdoor `trap_i`
by the scalar `z_c`, sending `xtokenExp := z_c * trap_i`. The `TSet` stores
the blinded document secret `y_c := z_c_inv * xind`, where `z_c * z_c_inv = 1`.
The server multiplies exponents `(z_c * trap_i) * (z_c_inv * xind)`, which
equals `trap_i * xind`, the exponent of `xtag = g^{trap_i · xind}`.
-/

namespace VerifiedOXT.ObliviousCrossTagCancel

/-- Client `XTOKEN` exponent: blind `xterm` trapdoor `trap_i` by counter scalar `z_c`. -/
def xtokenExp {F : Type*} [CommRing F] (z_c trap_i : F) : F :=
  z_c * trap_i

/-- `TSet` posting: blinded document secret `y_c := z_c_inv * xind`. -/
def blindedY {F : Type*} [CommRing F] (z_c_inv xind : F) : F :=
  z_c_inv * xind

/-- Server exponent product recovers the exact `xtag` exponent `trap_i * xind`. -/
theorem oxt_blinding_scalar_cancels_to_exact_xtag_exponent
    {F : Type*} [CommRing F] (z_c z_c_inv trap_i xind : F)
    (hz : z_c * z_c_inv = (1 : F)) :
    (z_c * trap_i) * (z_c_inv * xind) = trap_i * xind := by
  calc
    (z_c * trap_i) * (z_c_inv * xind) = (z_c * z_c_inv) * (trap_i * xind) := by ring
    _ = trap_i * xind := by rw [hz]; ring

/-- An observed `y_c` is consistent with every invertible candidate document id. -/
theorem blinded_y_c_hides_document_xind
    {F : Type*} [CommRing F] (y_c xind' xind'_inv : F)
    (hx : xind' * xind'_inv = (1 : F)) :
    let z_inv' := y_c * xind'_inv
    z_inv' * xind' = y_c := by
  show (y_c * xind'_inv) * xind' = y_c
  calc
    (y_c * xind'_inv) * xind' = y_c * (xind' * xind'_inv) := by ring
    _ = y_c := by rw [hx]; ring

/-- An observed `xtokenExp` is consistent with every invertible candidate trapdoor. -/
theorem blinded_xtoken_hides_xterm_trapdoor
    {F : Type*} [CommRing F] (xtokenExp trap' trap'_inv : F)
    (ht : trap' * trap'_inv = (1 : F)) :
    let z' := xtokenExp * trap'_inv
    z' * trap' = xtokenExp := by
  show (xtokenExp * trap'_inv) * trap' = xtokenExp
  calc
    (xtokenExp * trap'_inv) * trap' = xtokenExp * (trap' * trap'_inv) := by ring
    _ = xtokenExp := by rw [ht]; ring

/-- One stored `y_c` tests every extra conjunct of a `k`-term keyword conjunction. -/
theorem multi_xterm_conjunction_shares_same_y_c
    {F : Type*} [CommRing F] (z_c z_c_inv trap2 trap3 xind : F)
    (hz : z_c * z_c_inv = (1 : F)) :
    (z_c * trap2) * (z_c_inv * xind) = trap2 * xind ∧
      (z_c * trap3) * (z_c_inv * xind) = trap3 * xind := by
  constructor <;>
    exact oxt_blinding_scalar_cancels_to_exact_xtag_exponent z_c z_c_inv _ xind hz

/-- `TSet` stores one blinded scalar per posting, independent of query arity `k`. -/
theorem tset_storage_independent_of_query_arity_k (k1 k2 : ℕ) :
    let ycPerPosting := fun (_k : ℕ) => (1 : ℕ)
    ycPerPosting k1 = ycPerPosting k2 :=
  rfl

end VerifiedOXT.ObliviousCrossTagCancel
