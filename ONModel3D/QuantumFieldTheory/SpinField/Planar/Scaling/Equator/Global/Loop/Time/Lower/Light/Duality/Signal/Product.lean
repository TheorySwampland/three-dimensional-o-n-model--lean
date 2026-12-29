module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Pulse
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Reading the four pulses along a periodic path -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Recovery.Plane.Balance.Heat.Board

/-- The cyclic product collects each pulse at its marked edge. The last two
readings traverse those edges in reverse order. -/
theorem pulse_product {X : Type} [Fintype X] (d : Double X) (n : ℕ)
    (read : d.SpinTable n → d.SpinTable n → ℂ) {T L : ℕ} [NeZero T]
    (Z : Fin T → d.Tables n) {j r s t : ℤ}
    (i₁ i₂ i₃ i₄ : Fin T)
    (hj : (i₁.val:ℤ) = 2*(L:ℤ)-2*j) (hr : (i₂.val:ℤ) = 2*(L:ℤ)-2*r)
    (hs : (i₃.val:ℤ) = 6*(L:ℤ)-1+2*s) (ht : (i₄.val:ℤ) = 6*(L:ℤ)-1+2*t) :
    (∏ i : Fin T, pulse d n read L j r s t i.val (Z i) (Z (i+1))) =
      (read (Z i₁).1 (Z (i₁+1)).1 * star (read (Z i₂).2 (Z (i₂+1)).2)) *
      (star (read (Z (i₃+1)).1 (Z i₃).1) * read (Z (i₄+1)).2 (Z i₄).2) := by
  have coord (i a : Fin T) {x : ℤ} (hx : (a.val:ℤ) = x) : (i.val:ℤ) = x ↔ i = a := by
    constructor
    · intro he
      exact Fin.ext (by exact_mod_cast he.trans hx.symm)
    · rintro rfl
      exact hx
  simp only [pulse, coord _ _ hj, coord _ _ hr, coord _ _ hs, coord _ _ ht,
    Finset.prod_mul_distrib, apply_ite (star : ℂ → ℂ), star_one, Fintype.prod_ite_eq']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
