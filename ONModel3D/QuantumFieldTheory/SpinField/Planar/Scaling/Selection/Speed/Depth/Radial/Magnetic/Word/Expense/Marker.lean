module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The original marked reading has the sharp moment bound after interpolation with its terminal forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1200000

open Finset TreeJet WordJet PowerSeries
open scoped Classical

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {Q : Model Ω} {T : Kernel Ω Y} {P : Kernel Ω I} {V : Kernel Ω J}
    {k n p : ℕ} {γ δ η M H X Z : ℝ} {f : I → Direction} {g : J → Direction}

theorem marked_moment (hX : 8 ≤ X) (hZ : 1 ≤ Z) (hH : 0 < H) (h : 1 ≤ Z*H)
    (ht : ∀ o, 0 < Q.charge T o)
    (hf : ∀ i, testNorm k 1 (f i) ≤ Z*H)
    (hg : ∀ i, testNorm k 1 (g i) ≤ X^4*H)
    (hp : Q.price (T.join P) k (2*p) ≤ X)
    (hv : Q.price (T.join V) k p ≤ X)
    (he : (∑ o, testNorm k 1 (fiber Q P T f o - fiber Q V T g o)) ≤ loss Z p) :
    (∑ o, Q.charge T o * testNorm k 1 (numerator Q P T f H o)^p) ≤ X^(5*p+2) := by
  let z := numerator Q P T f H
  let u := numerator Q V T g H
  refine sum_interpolate (u := fun o => testNorm k 1 (u o))
    (e := fun o => testNorm k 1 (z o-u o))
    (Q.charge_nonneg T) (Q.charge_total T) (fun _ => apply_nonneg ..)
    (fun _ => apply_nonneg ..) (fun _ => apply_nonneg ..) ?_ hZ hX ?_ ?_ ?_
  · intro o
    have hm := map_add_le_add (testNorm k 1) (u o) (z o-u o)
    rwa [add_comm _ (z o-u o),sub_add_cancel] at hm
  · exact (numerator_moment hH (zero_le_one.trans hZ) hf ht P (2*p)).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))
  · exact (numerator_moment hH (by positivity) hg ht V p).trans
      (mul_le_mul_of_nonneg_left hv (by positivity))
  exact (numerator_error hH he).trans (mul_le_mul_of_nonneg_right
    ((inv_le_iff_one_le_mul₀ hH).mpr h) (loss_pos hZ p).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
