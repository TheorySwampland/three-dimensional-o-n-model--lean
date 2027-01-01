module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Error
import Mathlib.Tactic.Ring

/-! Compare each averaged scalar orbit against the corresponding central pairing. The two central values may come from different testing vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

variable {a b : ℝ → ℂ} {A B : ℝ} {m : ℕ} {X Y : H}

variable {u : ℝ}

private theorem compare_one (ha : Moderate a) (hL : 0 ≤ L)
    (hw : w = z ∨ w = z+height ∨ w = z-height)
    (hx : ‖x‖ ≤ exp (A*L+B) * (1+L)^m)
    (hs : ‖cut S n z L v - cut S n w L X‖ ≤ exp (-(L^2)/8))
    (ht : ∀ t ∈ Icc (-L) L, ‖⟪unitary S (-t) X,x⟫_ℂ - a t‖ ≤ u) :
    ‖⟪cut S n z L v,x⟫_ℂ - average a n w L‖ ≤
      exp (A*L+B) * (1+L)^m * exp (-(1/8)*L^2) + budget n z * u := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪cut S n w L X,x⟫_ℂ _).trans
    (add_le_add ?_ (error ha hL hw ht n))
  rw [← inner_sub_left,mul_comm _ (exp (-(1/8)*L^2)),
    show -(1/8:ℝ)*L^2 = -(L^2)/8 by ring]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hs hx (norm_nonneg _) (Real.exp_pos _).le)

theorem Evidence.comparison (e : Evidence S v n z L A B m u a b x y X Y)
    (ha : Moderate a) (hb : Moderate b) (hL : 0 ≤ L) :
    ‖average a n (z-height) L - average b n (z+height) L‖ ≤
      2 * (exp (A*L+B) * (1+L)^m * exp (-(1/8)*L^2) + budget n z * u) + u := by
  have hy := compare_one ha hL (.inr (.inr rfl)) e.costY e.shiftY e.outer
  have hx := compare_one hb hL (.inr (.inl rfl)) e.costX e.shiftX e.inner
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪cut S n z L v,x⟫_ℂ _).trans ?_
  rw [norm_sub_rev (average b n (z+height) L)]
  refine (add_le_add hx ((norm_sub_le_norm_sub_add_norm_sub _
    ⟪cut S n z L v,y⟫_ℂ _).trans (add_le_add e.central hy))).trans ?_
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
