module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Test
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite information forces domination of the joint support by the independent support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.PulseWord.Algebra

variable {a b c d : H →L[ℂ] H}

variable {T : Carrier H →L[ℂ] Carrier H} {h : Apart A B}

theorem keep_left (ht : T ∈ coupled h) (x : H) :
    left (leftOut (T (left x))) = T (left x) := by
  have he := VonNeumannAlgebra.mem_commutant_iff.mp (live_mem h) T ht
  exact DFunLike.congr_fun he.symm (left x)

theorem keep_right (ht : T ∈ coupled h) (x : Product H) :
    right (rightOut (T (right x))) = T (right x) := by
  have he := VonNeumannAlgebra.mem_commutant_iff.mp (copy_mem h) T ht
  exact DFunLike.congr_fun he.symm (right x)

theorem projection_mean (ht : T ∈ coupled h) (hp : IsStarProjection T) (x : H) :
    inner ℂ x (leftOut (T (left x))) = ((‖leftOut (T (left x))‖ ^ 2 : ℝ) : ℂ) := by
  have hi : T * T = T := hp.isIdempotentElem
  have he (y : H) : inner ℂ y y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [← he,← left_inner x,
    ← left_inner (leftOut (T (left x))),keep_left ht,
    ← ContinuousLinearMap.adjoint_inner_right T,
    ← ContinuousLinearMap.star_eq_adjoint,hp.isSelfAdjoint.star_eq,
    ← mul_apply_eq_comp,hi]

theorem singular_bound (ht : T ∈ coupled h) (hp : IsStarProjection T)
    (hΩ : ‖Ω‖ = 1) (hz : T (right (pair Ω Ω)) = 0) {t : ℝ} (hs : 0 < t) :
    ‖leftOut (T (left Ω))‖ ^ 2 / t ≤ resolvent Ω A B t := by
  have hm := (coupled h).toStarSubalgebra.smul_mem ht ((t⁻¹ : ℝ) : ℂ)
  have hb := coupled_bound (h := h) hm hΩ hs
  have he : T (basePoint Ω) = T (left Ω) := by
    have hd : basePoint Ω = left Ω + right (pair Ω Ω) := resolve (basePoint Ω)
    rw [hd,map_add,hz,add_zero]
  have hr : rightOut (T (left Ω)) = 0 :=
    congrArg rightOut (keep_left ht Ω).symm
  rw [star_smul,hp.isSelfAdjoint.star_eq,smul_apply,smul_apply,he,
    map_smul,map_smul,hr,smul_zero,norm_zero,inner_smul_right,
    projection_mean ht hp,← Complex.ofReal_mul,Complex.ofReal_re,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)] at hb
  refine le_trans (le_of_eq ?_) hb
  field_simp
  ring

theorem singular_zero (ht : T ∈ coupled h) (hp : IsStarProjection T)
    (hΩ : ‖Ω‖ = 1) (hi : FiniteInfo Ω A B) (hz : T (right (pair Ω Ω)) = 0) :
    T (left Ω) = 0 := by
  have he := no_pole hi (fun _ hs => singular_bound ht hp hΩ hz hs)
  have hv := norm_eq_zero.mp (sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _)))
  rw [← keep_left ht Ω,hv,map_zero]

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
