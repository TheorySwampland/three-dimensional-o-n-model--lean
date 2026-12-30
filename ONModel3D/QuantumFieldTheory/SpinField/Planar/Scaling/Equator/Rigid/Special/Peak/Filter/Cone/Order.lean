module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Tactic.Linarith

/-! A positive contraction commuting with another contraction
cannot increase the size of its complementary difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B C : ℝ → H →L[ℂ] H} {x y z v : H}

attribute [local instance] InnerProductSpace.complexToReal

variable {U V : H →L[ℂ] H}

theorem contraction_nonneg (hs : ∀ x y, ⟪x,U y⟫_ℂ = ⟪U x,y⟫_ℂ)
    (hc : ∀ x, ‖U x‖ ≤ ‖x‖) : 0 ≤ 1-U := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  constructor
  · intro x y
    change ⟪x-U x,y⟫_ℂ = ⟪x,y-U y⟫_ℂ
    rw [inner_sub_left,inner_sub_right,hs]
  intro x
  change 0 ≤ RCLike.re ⟪x-U x,x⟫_ℂ
  rw [← real_inner_eq_re_inner ℂ,inner_sub_left,real_inner_self_eq_norm_sq,sq]
  exact sub_nonneg.mpr ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)))

theorem positive_square (hs : ∀ x y, ⟪x,V y⟫_ℂ = ⟪V x,y⟫_ℂ)
    (hp : ∀ x, U x = V (V x)) : 0 ≤ U := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  constructor
  · intro x y
    change ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ
    rw [hp,hp,← hs (V x),hs x]
  intro x
  change 0 ≤ RCLike.re ⟪U x,x⟫_ℂ
  rw [hp,← hs,← real_inner_eq_re_inner ℂ,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem difference_le [CompleteSpace H] (hu : 0 ≤ U) (hu' : 0 ≤ 1-U) (hv : 0 ≤ 1-V)
    (hc : Commute U V) (x : H) : ‖U x - x‖ ≤ ‖U (V x) - x‖ := by
  have h₁ : Commute U (1-V) := (Commute.one_right U).sub_right hc
  have h₂ : Commute (1-U) (U*(1-V)) :=
    (Commute.one_left _).sub_left ((Commute.refl U).mul_right h₁)
  have hm := Commute.mul_nonneg hu' (Commute.mul_nonneg hu hv h₁) h₂
  have hn : 0 ≤ ⟪x-U x,U x-U (V x)⟫_ℝ := by
    have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp hm).re_inner_nonneg_right x
    change 0 ≤ RCLike.re ⟪x,(1-U) ((U*(1-V)) x)⟫_ℂ at h
    rw [← (ContinuousLinearMap.nonneg_iff_isPositive.mp hu').inner_left_eq_inner_right] at h
    rw [real_inner_eq_re_inner ℂ,← map_sub]
    exact h
  rw [norm_sub_rev,norm_sub_rev (U (V x))]
  rcases (norm_nonneg (x-U x)).eq_or_lt with hz | hz
  · exact hz ▸ norm_nonneg _
  apply le_of_mul_le_mul_left _ hz
  refine le_trans ?_ (real_inner_le_norm _ _)
  rw [← sq, ← real_inner_self_eq_norm_sq, ← sub_nonneg, ← inner_sub_right,
    sub_sub_sub_cancel_left]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
