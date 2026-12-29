module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.CStarAlgebra.Exponential
import UniqueCFT.Analysis.Modular.Generation.Motion
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The phases of a bounded reading. They stay in the algebra of the reading,
pass through every intertwiner, and multiply square-integrable functions
by the pointwise phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The unitary with the generator B and the parameter r. -/
def phase (B : E →L[ℂ] E) (r : ℝ) : E →L[ℂ] E := NormedSpace.exp ((Complex.I * r) • B)

theorem phase_mem {N : VonNeumannAlgebra E} {B : E →L[ℂ] E} (hB : B ∈ N) (r : ℝ) : phase B r ∈ N := by
  rw [← VonNeumannAlgebra.commutant_commutant N,VonNeumannAlgebra.mem_commutant_iff] at hB ⊢
  intro A hA
  exact (((show Commute A B from hB A hA).smul_right (Complex.I * r)).exp_right).eq

theorem phase_norm {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (r : ℝ) : ‖phase B r‖ ≤ 1 := by
  have hs : (Complex.I * r) • B ∈ skewAdjoint (E →L[ℂ] E) := by
    rw [skewAdjoint.mem_iff,star_smul,hB.star_eq]
    simp
  let : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ _
  have hu : star (phase B r) * phase B r = 1 :=
    (Unitary.mem_iff.mp (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hs)).1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,norm_eq_sqrt_re_inner (𝕜 := ℂ),← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,hu,norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
  rfl

theorem phase_star {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (r : ℝ) : star (phase B r) = phase B (-r) := by
  rw [phase,NormedSpace.star_exp,star_smul,hB.star_eq,phase]
  congr 2
  simp

theorem phase_intertwine (j : F →L[ℂ] E) {B : E →L[ℂ] E} {M : F →L[ℂ] F}
    (h : ∀ x, B (j x) = j (M x)) (r : ℝ) (x : F) : phase B r (j x) = j (phase M r x) := by
  let c := Complex.I * (r:ℂ)
  have he (n : ℕ) : j (((c • M)^n) x) = ((c • B)^n) (j x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih,smul_apply,smul_apply,h,map_smul]
  have h₁ := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • M)).mapL
    (ContinuousLinearMap.apply ℂ F x)).mapL j
  have h₂ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • B)).mapL
    (ContinuousLinearMap.apply ℂ E (j x))
  refine (HasSum.unique (h₁.congr_fun fun n => ?_) h₂).symm
  change _ = j (((n.factorial : ℂ)⁻¹ • (c • M) ^ n) x)
  change ((n.factorial : ℂ)⁻¹ • (c • B) ^ n) (j x) = _
  rw [smul_apply,smul_apply,map_smul,he]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem phase_ae {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {g : X → ℝ}
    (h : ∀ v, ⇑(T v) =ᵐ[μ] fun w => (g w : ℂ) * v w) (r : ℝ) (v : Lp ℂ 2 μ) :
    ⇑(phase T r v) =ᵐ[μ] fun w => Complex.exp (Complex.I * r * g w) * v w := by
  let c := Complex.I * (r:ℂ)
  have hp (n : ℕ) : ⇑(((c • T)^n) v) =ᵐ[μ] fun w => (c * g w)^n * v w := by
    induction n with
    | zero => exact .of_forall fun w => by simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,smul_apply]
      filter_upwards [Lp.coeFn_smul c (T (((c • T)^n) v)),h (((c • T)^n) v),ih] with w h₁ h₂ h₃
      rw [h₁,Pi.smul_apply,h₂,h₃,smul_eq_mul]
      ring
  let s (N : ℕ) := ∑ n ∈ range N, ((n.factorial : ℂ)⁻¹ • (c • T)^n) v
  have hs : Tendsto s atTop (𝓝 (phase T r v)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • T)).mapL
      (ContinuousLinearMap.apply ℂ _ v)).tendsto_sum_nat
  have hs' (N : ℕ) : ⇑(s N) =ᵐ[μ] fun w => (∑ n ∈ range N, (c * g w)^n / (n.factorial : ℂ)) * v w := by
    induction N with
    | zero =>
      simp only [s,range_zero,sum_empty,zero_mul]
      exact Lp.coeFn_zero ℂ 2 μ
    | succ N ih =>
      have he : s (N+1) = s N + ((N.factorial : ℂ)⁻¹ • ((c • T)^N) v) := sum_range_succ _ _
      rw [he]
      filter_upwards [Lp.coeFn_add (s N) ((N.factorial : ℂ)⁻¹ • ((c • T)^N) v),ih,
        Lp.coeFn_smul (N.factorial : ℂ)⁻¹ (((c • T)^N) v),hp N] with w h₁ h₂ h₃ h₄
      rw [h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,h₄,sum_range_succ,smul_eq_mul]
      ring
  obtain ⟨u,hu,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  filter_upwards [ht,ae_all_iff.mpr hs'] with w h₁ h₂
  refine tendsto_nhds_unique h₁ ?_
  simp only [h₂]
  have he : HasSum (fun n : ℕ => (c * g w)^n / (n.factorial : ℂ)) (Complex.exp (c * g w)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (c * g w)
  exact ((he.tendsto_sum_nat.comp hu.tendsto_atTop).mul_const (v w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
