module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Two orders of the time evolution and their commutator -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def order (U : ℂ → H →L[ℂ] H) (Ω : H) (X Y : H →L[ℂ] H) (z : ℂ) :=
  inner ℂ Ω (Y (U z (X Ω)))

variable {U : ℂ → H →L[ℂ] H} {Ω : H} {X Y : H →L[ℂ] H} {z : ℂ} {C A B : ℝ}

theorem order_zero (h : U 0 = 1) (Ω : H) (X Y : H →L[ℂ] H) :
    order U Ω X Y 0 = inner ℂ Ω (Y (X Ω)) := by
  rw [order,h]
  rfl

theorem order_entire (hd : Differentiable ℂ U) (Ω : H) (X Y : H →L[ℂ] H) :
    Differentiable ℂ (order U Ω X Y) := by
  have he : Differentiable ℂ (fun z => U z (X Ω)) :=
    (ContinuousLinearMap.apply ℂ H (X Ω)).differentiable.comp hd
  exact (innerSL ℂ Ω).differentiable.comp (Y.differentiable.comp he)

theorem order_bound (hΩ : ‖Ω‖ ≤ C) (hX : ‖X‖ ≤ A) (hY : ‖Y‖ ≤ B) (hu : ‖U z‖ ≤ 1) :
    ‖order U Ω X Y z‖ ≤ C*(B*(A*C)) := by
  have hc := (norm_nonneg _).trans hΩ
  have hb := (norm_nonneg _).trans hY
  have hx := (X.le_opNorm Ω).trans (mul_le_mul hX hΩ (norm_nonneg _)
    ((norm_nonneg _).trans hX))
  have hi := ((U z).le_opNorm (X Ω)).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hy := (Y.le_opNorm (U z (X Ω))).trans
    (mul_le_mul hY (hi.trans hx) (norm_nonneg _) hb)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul hΩ hy (norm_nonneg _) hc)

theorem order_sub (hU : ∀ z, U z Ω = Ω) (hU' : ∀ z x, inner ℂ Ω (U z x) = inner ℂ Ω x)
    (X Y : H →L[ℂ] H) (z : ℂ) :
    order U Ω X Y z - order U Ω Y X (-z) =
      inner ℂ Ω ((Y*(U z*X*U (-z))-(U z*X*U (-z))*Y) Ω) := by
  change _ = inner ℂ Ω (Y (U z (X (U (-z) Ω))) - U z (X (U (-z) (Y Ω))))
  rw [inner_sub_right,hU,hU']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
