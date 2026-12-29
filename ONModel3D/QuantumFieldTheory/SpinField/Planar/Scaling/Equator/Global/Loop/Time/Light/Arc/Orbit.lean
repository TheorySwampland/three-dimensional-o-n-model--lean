module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Ordered amplitudes between two states -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def orbit (U : ℂ → H →L[ℂ] H) (ξ Ω : H) (X Y : H →L[ℂ] H) (z : ℂ) :=
  inner ℂ ξ (Y (U z (X Ω)))

variable {U : ℂ → H →L[ℂ] H} {ξ Ω : H} {X Y : H →L[ℂ] H} {z : ℂ} {C D A B : ℝ}

theorem orbit_zero (h : U 0 = 1) (ξ Ω : H) (X Y : H →L[ℂ] H) :
    orbit U ξ Ω X Y 0 = inner ℂ ξ (Y (X Ω)) := by
  rw [orbit,h]
  rfl

theorem orbit_entire (hd : Differentiable ℂ U) (ξ Ω : H) (X Y : H →L[ℂ] H) :
    Differentiable ℂ (orbit U ξ Ω X Y) := by
  have he : Differentiable ℂ (fun z => U z (X Ω)) :=
    (ContinuousLinearMap.apply ℂ H (X Ω)).differentiable.comp hd
  exact (innerSL ℂ ξ).differentiable.comp (Y.differentiable.comp he)

theorem orbit_bound (hξ : ‖ξ‖ ≤ D) (hΩ : ‖Ω‖ ≤ C) (hX : ‖X‖ ≤ A) (hY : ‖Y‖ ≤ B) (hu : ‖U z‖ ≤ 1) :
    ‖orbit U ξ Ω X Y z‖ ≤ D*(B*(A*C)) := by
  have hc := (norm_nonneg _).trans hξ
  have hb := (norm_nonneg _).trans hY
  have hx := (X.le_opNorm Ω).trans (mul_le_mul hX hΩ (norm_nonneg _)
    ((norm_nonneg _).trans hX))
  have hi := ((U z).le_opNorm (X Ω)).trans (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hy := (Y.le_opNorm (U z (X Ω))).trans
    (mul_le_mul hY (hi.trans hx) (norm_nonneg _) hb)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul hξ hy (norm_nonneg _) hc)

theorem orbit_error {x M N : ℝ} (hΩ : U (-(x:ℂ)) Ω = Ω)
    (ht : ∀ v, inner ℂ ξ (U x v) = inner ℂ (U (-(x:ℂ)) ξ) v)
    (hξ : ‖U (-(x:ℂ)) ξ-ξ‖ ≤ M*|x|)
    (hb : ‖X (U (-(x:ℂ)) (Y Ω))‖ ≤ B)
    (hc : ‖inner ℂ ξ ((Y*(U x*X*U (-(x:ℂ)))-(U x*X*U (-(x:ℂ)))*Y) Ω)‖ ≤ N*|x|) :
    ‖orbit U ξ Ω X Y x - orbit U ξ Ω Y X (-(x:ℂ))‖ ≤ (N+M*B)*|x| := by
  let v := X (U (-(x:ℂ)) (Y Ω))
  change ‖inner ℂ ξ (Y (U x (X (U (-(x:ℂ)) Ω))) - U x v)‖ ≤ _ at hc
  rw [inner_sub_right,hΩ,ht] at hc
  unfold orbit
  rw [← sub_add_sub_cancel _ (inner ℂ (U (-(x:ℂ)) ξ) v) _,add_mul]
  refine (norm_add_le ..).trans (add_le_add hc ?_)
  change ‖inner ℂ (U (-(x:ℂ)) ξ) v - inner ℂ ξ v‖ ≤ _
  rw [← inner_sub_left,mul_right_comm]
  exact (norm_inner_le_norm ..).trans
    (mul_le_mul hξ hb (norm_nonneg _) ((norm_nonneg _).trans hξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
end
