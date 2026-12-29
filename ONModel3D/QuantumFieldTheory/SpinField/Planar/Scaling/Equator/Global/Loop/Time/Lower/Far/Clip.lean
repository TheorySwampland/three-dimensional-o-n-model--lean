module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Link
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Commutation and uniform coefficient bounds for a contraction used on both sides of a reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Far

open ContinuousLinearMap
open scoped InnerProductSpace

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

def clip (L : H →L[ℂ] D) (Y : D →L[ℂ] D) : H →L[ℂ] H :=
  L.adjoint.comp (Y.comp L)

theorem clip_inner (L : H →L[ℂ] D) (Y : D →L[ℂ] D) (x y : H) :
    inner ℂ x (clip L Y y) = inner ℂ (L x) (Y (L y)) := adjoint_inner_right _ _ _

theorem clip_commute {L : H →L[ℂ] D} {Y B : D →L[ℂ] D} {A : H →L[ℂ] H}
    (h : Commute Y B) (ha : ∀ x, L (A x) = B (L x))
    (hb : ∀ x, L (star A x) = star B (L x)) :
    Commute (clip L Y) A := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x (clip L Y (A y)) = inner ℂ x (A (clip L Y y))
  rw [← adjoint_inner_left A,← star_eq_adjoint,clip_inner,clip_inner,ha,hb,
    star_eq_adjoint,adjoint_inner_left]
  exact congrArg (fun T : D →L[ℂ] D => inner ℂ (L x) (T (L y))) h.eq

theorem clip_norm {L : H →L[ℂ] D} (hL : ‖L‖ ≤ 1) (Y : D →L[ℂ] D) :
    ‖clip L Y‖ ≤ ‖Y‖ := by
  have hs : ‖L.adjoint‖ ≤ 1 := by rwa [adjoint.norm_map]
  exact (L.adjoint.opNorm_comp_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hs).trans
      ((Y.opNorm_comp_le L).trans (mul_le_of_le_one_right (norm_nonneg _) hL)))

omit [CompleteSpace H] in
theorem inner_bound {x y : H} {δ : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x-y‖ ≤ δ)
    (A B : H →L[ℂ] H) : ‖inner ℂ (A x) (B x) - inner ℂ (A y) (B y)‖ ≤
      (2*δ*‖B‖)*‖A‖ := by
  have hn : 0 ≤ δ := (norm_nonneg _).trans h
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (A y) (B x)) _)
  rw [← inner_sub_left,← inner_sub_right,← map_sub,← map_sub]
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (A (x-y)) (B x)).trans
    (mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (norm_nonneg _) (by positivity))
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (A y) (B (x-y))).trans
    (mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (norm_nonneg _) (by positivity))
  refine (add_le_add h₁ h₂).trans ?_
  calc
    _ ≤ ‖A‖*δ*(‖B‖*1) + ‖A‖*1*(‖B‖*δ) := by gcongr
    _ = _ := by ring

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
