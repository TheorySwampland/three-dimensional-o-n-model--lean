module

public import UniqueCFT.Entropy.WordRay
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare two vector states on a local algebra by testing opposite
observables with a common scalar shift. Rayleigh quotients give the
exact norm bound on their span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align

open Complex
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x y : H} {ε : ℝ}

local notation "Op" => H →L[ℂ] H

/-- A uniform bound on the difference of the restrictions to the algebra. -/
def Close (M : VonNeumannAlgebra H) (x y : H) (ε : ℝ) : Prop :=
  ∀ a ∈ M, ‖a‖ ≤ 1 → ‖expect x a - expect y a‖ ≤ ε

theorem Close.bound (h : Close M x y ε) {a : Op} (ha : a ∈ M) :
    ‖expect x a - expect y a‖ ≤ ε * ‖a‖ := by
  by_cases hz : a = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have h₁ := h ((‖a‖:ℂ)⁻¹ • a) (M.toStarSubalgebra.smul_mem ha _) (by
    rw [norm_smul,norm_inv,norm_real,norm_norm,inv_mul_cancel₀ hp.ne'])
  rw [map_smul,map_smul,← smul_sub,norm_smul,norm_inv,norm_real,norm_norm,
    inv_mul_le_iff₀ hp,mul_comm] at h₁
  exact h₁

private def part (a : Op) := ((↑((2:ℝ)⁻¹)):ℂ) • (a + star a)

private theorem part_self (a : Op) : IsSelfAdjoint (part a) := by
  rw [IsSelfAdjoint,part,star_smul,Complex.star_def,conj_ofReal,star_add,star_star,add_comm]

private theorem real_part (a : Op) (z : H) : (expect z (part a)).re = (expect z a).re := by
  rw [part,map_smul,map_add,expect_star,smul_eq_mul,re_ofReal_mul,add_re,Complex.star_def,conj_re]
  ring

omit [CompleteSpace H] in
private theorem ray (a : Op) (v : H) :
    a.rayleighQuotient v = (expect v a).re / ‖v‖^2 := by
  change (inner ℂ (a v) v).re / ‖v‖^2 = (inner ℂ v (a v)).re / ‖v‖^2
  rw [← inner_conj_symm,conj_re]

omit [CompleteSpace H] in
private theorem scalar_ray (c : ℂ) {v : H} (hv : v ≠ 0) :
    (c • (1 : Op)).rayleighQuotient v = c.re := by
  rw [ray,map_smul,smul_eq_mul,expect_apply,one_apply_eq_self,inner_self_eq_norm_sq_to_K]
  change (c * ((‖v‖ : ℂ)^2)).re / ‖v‖^2 = _
  rw [← Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))

private theorem shift_le (hx : ‖x‖ = 1) (a : Op) (c : ℂ) :
    ‖part a‖ + c.re ≤ max ‖c • (1:Op)+a‖ ‖c • (1:Op)-a‖ := by
  let r := max ‖c • (1:Op)+a‖ ‖c • (1:Op)-a‖
  have h₁ (v : H) (hv : v ≠ 0) : |a.rayleighQuotient v| ≤ r - c.re := by
    have h₂ := (le_abs_self _).trans (((c • (1:Op) + a).rayleighQuotient_le_norm v).trans
      (le_max_left _ ‖c • (1:Op)-a‖))
    have h₃ := (le_abs_self _).trans (((c • (1:Op) - a).rayleighQuotient_le_norm v).trans
      (le_max_right ‖c • (1:Op)+a‖ _))
    rw [ContinuousLinearMap.rayleighQuotient_add,scalar_ray c hv] at h₂
    rw [sub_eq_add_neg,ContinuousLinearMap.rayleighQuotient_add,
      ContinuousLinearMap.rayleighQuotient_neg_apply,scalar_ray c hv,
      ← sub_eq_add_neg (c • (1:Op)) a] at h₃
    unfold r
    exact abs_le.mpr ⟨by linarith only [h₃],by linarith only [h₂]⟩
  rw [← le_sub_iff_add_le,ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (part_self a))]
  refine ciSup_le fun v => ?_
  by_cases hv : v = 0
  · rw [hv,ContinuousLinearMap.rayleighQuotient_apply_zero,abs_zero]
    exact (abs_nonneg _).trans (h₁ x (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)))
  rw [ray,real_part,← ray]
  exact h₁ v hv

private theorem pair_real (hx : ‖x‖ = 1) (hε : 0 ≤ ε) (h : Close M x y ε)
    {a : Op} (ha : a ∈ M) (c : ℂ) :
    ((ε:ℂ)*c + (expect x a - expect y a)).re ≤
      ε * max ‖c • (1:Op)+a‖ ‖c • (1:Op)-a‖ := by
  have hp : part a ∈ M := M.toStarSubalgebra.smul_mem (add_mem ha (star_mem ha)) _
  have hu := (re_le_norm _).trans (h.bound hp)
  rw [sub_re,real_part,real_part] at hu
  rw [add_re,re_ofReal_mul,sub_re]
  linarith only [hu,mul_le_mul_of_nonneg_left (shift_le hx a c) hε]

private theorem phase (z : ℂ) : ∃ d : ℂ, ‖d‖ = 1 ∧ d*z = ‖z‖ := by
  rcases eq_or_ne z 0 with hz|hz
  · exact ⟨1,norm_one,by simp [hz]⟩
  refine ⟨star z / ‖z‖,?_,?_⟩
  · rw [norm_div,norm_star,norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr hz)]
  rw [div_mul_eq_mul_div,div_eq_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
    Complex.star_def,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,ofReal_pow,sq]

theorem pair_norm (hx : ‖x‖ = 1) (hε : 0 ≤ ε) (h : Close M x y ε)
    {a : Op} (ha : a ∈ M) (c : ℂ) :
    ‖(ε:ℂ)*c + (expect x a - expect y a)‖ ≤
      ε * max ‖c • (1:Op)+a‖ ‖c • (1:Op)-a‖ := by
  obtain ⟨d,hd,he⟩ := phase ((ε:ℂ)*c + (expect x a - expect y a))
  have hb := pair_real hx hε h (a := d • a) (M.toStarSubalgebra.smul_mem ha d) (d*c)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,mul_left_comm (ε:ℂ),
    ← mul_add,he,ofReal_re,mul_smul,← smul_add,← smul_sub,norm_smul,norm_smul,hd,
    one_mul,one_mul] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Align
end
