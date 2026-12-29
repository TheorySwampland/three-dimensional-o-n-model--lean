module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Seed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-sided scalar expansion controls the absolute first modular
moment. The vector need not be differentiated in the ambient space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω x : E} {d : ℂ}

def diagonal (Ω : E) (M : VonNeumannAlgebra E) (x : E) (s : ℝ) :=
  ⟪x,boostAt Ω M (Real.exp s) x⟫_ℂ

def Expansion (Ω : E) (M : VonNeumannAlgebra E) (x : E) (d : ℂ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, |s| ≤ 1 →
    ‖diagonal Ω M x s - diagonal Ω M x 0 - (s:ℂ)*d‖ ≤ B*s^2

theorem Expansion.derivative (h : Expansion Ω M x d) :
    HasDerivAt (diagonal Ω M x) d 0 := by
  obtain ⟨B,_,hb⟩ := h
  have hl : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun s : ℝ => B*‖s‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using hl.norm.const_mul B
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin, hl.abs.eventually
    (ge_mem_nhds (by simp : |(0:ℝ)| < 1))] with s hn hs
  have hn' : s ≠ 0 := hn
  have he : slope (diagonal Ω M x) 0 s - d =
      s⁻¹ • (diagonal Ω M x s - diagonal Ω M x 0 - (s:ℂ)*d) := by
    rw [slope_def_module,sub_zero,← Complex.real_smul,smul_sub _ _ (s • d),inv_smul_smul₀ hn']
  rw [he,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn')]
  rw [mul_left_comm,← sq,Real.norm_eq_abs,sq_abs]
  exact hb s hs

private theorem displacement (hm : StandardAt M Ω) (x : E) (s : ℝ) :
    dist (boostAt Ω M (Real.exp s) x) x ^ 2 =
      - (diagonal Ω M x s - diagonal Ω M x 0).re -
        (diagonal Ω M x (-s) - diagonal Ω M x 0).re := by
  let S := standard hm.1 hm.2
  have he : (⟪x,motion S (-s) x⟫_ℂ).re = (⟪x,motion S s x⟫_ℂ).re := by
    rw [← (motion S s).inner_map_map, ← motion_add, add_neg_cancel, motion_zero,
      ← inner_conj_symm, Complex.conj_re]
  simp only [diagonal,boostAt_eq hm,Real.log_exp,dist_comm _ x,dist_eq_norm]
  change ‖x-motion S s x‖^2 = - (⟪x,motion S s x⟫_ℂ - ⟪x,motion S 0 x⟫_ℂ).re -
    (⟪x,motion S (-s) x⟫_ℂ - ⟪x,motion S 0 x⟫_ℂ).re
  rw [motion_zero,Complex.sub_re,Complex.sub_re,he,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) x,
    norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map]
  change ‖x‖^2 - 2*(⟪x,motion S s x⟫_ℂ).re + ‖x‖^2 = _
  ring

theorem Expansion.bounded (h : Expansion Ω M x d) (hm : StandardAt M Ω) :
    Bounded (sample Ω M) x := by
  obtain ⟨B,hB,hb⟩ := h
  have hstep (n : ℕ) : |Pulse.step n| ≤ ((2:ℝ)^n)⁻¹ := by
    rw [Pulse.step, abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))]
    simpa only [add_sub_cancel_left] using
      Real.log_le_sub_one_of_pos (show 0 < 1 + ((2:ℝ)^n)⁻¹ by positivity)
  have hd (n : ℕ) : dist (sample Ω M n x) x ^ 2 ≤ (2*B) * (((2:ℝ)^n)⁻¹)^2 := by
    let s := Pulse.step n
    have hs : |s| ≤ 1 := (hstep n).trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
    have hl := (Complex.abs_re_le_norm _).trans (hb s hs)
    have hr := (Complex.abs_re_le_norm _).trans (hb (-s) (by rwa [abs_neg]))
    rw [Complex.sub_re] at hl
    rw [Complex.sub_re, Complex.ofReal_neg, neg_mul, Complex.neg_re, neg_sq] at hr
    have he : sample Ω M n = boostAt Ω M (Real.exp s) := by
      rw [sample,show Real.exp s = 1 + ((2:ℝ)^n)⁻¹ from Real.exp_log (by positivity)]
    rw [he,displacement hm]
    have hq : s^2 ≤ (((2:ℝ)^n)⁻¹)^2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg _) (hstep n) _
    linarith only [(abs_le.mp hl).1,(abs_le.mp hr).1,mul_le_mul_of_nonneg_left hq hB]
  refine ⟨2*B*2, fun N => ?_⟩
  calc
    _ ≤ ∑ n ∈ Finset.range N, 2*B*(1/2:ℝ)^n := by
      refine Finset.sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left (hd n)
        (pow_nonneg zero_le_two n)).trans_eq ?_
      rw [div_pow,one_pow]
      field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
      norm_num
      linarith only [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) N]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
end
