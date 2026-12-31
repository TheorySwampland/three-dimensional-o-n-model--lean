module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Operator
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.Positivity

/-! Sum the multiplication series in the plane space before projection and the operator series after it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

namespace Multiplier

theorem exp_coeff (n : ℕ) :
    ‖(n.factorial : ℂ)⁻¹‖ = (n.factorial : ℝ)⁻¹ := by simp

theorem real_series (c : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * c^n) (exp c) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c

private theorem operator_bound (B : H →L[ℂ] H) (hb : ‖B‖ ≤ c) :
    ‖NormedSpace.exp B‖ ≤ exp c := by
  have hc := (norm_nonneg B).trans hb
  refine ContinuousLinearMap.opNorm_le_bound _ (exp_pos c).le fun x => ?_
  have hpow (n : ℕ) : ‖(B^n) x‖ ≤ c^n * ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc]
      exact (B.le_of_opNorm_le hb _).trans (mul_le_mul_of_nonneg_left ih hc)
  have h := (ContinuousLinearMap.apply ℂ H x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B)
  refine h.norm_le_of_bounded ((real_series c).mul_right ‖x‖) fun n => ?_
  change ‖(n.factorial : ℂ)⁻¹ • (B^n) x‖ ≤ _
  rw [norm_smul,exp_coeff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpow n) (by positivity)

theorem lift_series (hX : ∀ w, |X w| ≤ c) (B : H →L[ℂ] H)
    (hB : ∀ Y : Lp ℂ 2 Q.toMeasure, ∃ Z : Lp ℂ 2 Q.toMeasure,
      ⇑Z =ᵐ[Q.toMeasure] (fun w => (X w : ℂ) * Y w) ∧ B (j (project Q Y)) = j (project Q Z))
    (Y : Lp ℂ 2 Q.toMeasure) :
    ∃ Z : Lp ℂ 2 Q.toMeasure, ⇑Z =ᵐ[Q.toMeasure] (fun w => (exp (X w) : ℂ) * Y w) ∧
      NormedSpace.exp B (j (project Q Y)) = j (project Q Z) := by
  have hp (n : ℕ) : ∃ Z : Lp ℂ 2 Q.toMeasure,
      ⇑Z =ᵐ[Q.toMeasure] (fun w => (X w : ℂ)^n * Y w) ∧
        (B^n) (j (project Q Y)) = j (project Q Z) := by
    induction n with
    | zero => exact ⟨Y,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨Z,hz,hZ⟩ := ih
      obtain ⟨W,hw,hW⟩ := hB Z
      refine ⟨W,?_,?_⟩
      · filter_upwards [hz,hw] with w he he'
        rw [he',he,pow_succ',mul_assoc]
      · rw [pow_succ',mul_apply_eq_comp,hZ,hW]
  choose Z hz hZ using hp
  let f := fun n : ℕ => (n.factorial : ℂ)⁻¹ • Z n
  have hs : Summable (fun n => ‖f n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((real_series c).mul_right ‖Y‖).summable
    intro n
    unfold f
    rw [norm_smul,exp_coeff,mul_assoc]
    refine mul_le_mul_of_nonneg_left (Lp.norm_le_mul_norm_of_ae_le_mul ?_) (by positivity)
    filter_upwards [hz n] with w hw
    rw [hw,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hX w) n) (norm_nonneg _)
  have hsm (n : ℕ) : ∀ᵐ w ∂Q.toMeasure, f n w = (n.factorial : ℂ)⁻¹ • Z n w :=
    Lp.coeFn_smul (n.factorial : ℂ)⁻¹ (Z n)
  refine ⟨∑' n, f n,?_,?_⟩
  · filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs),
      ae_all_iff.mpr hz,ae_all_iff.mpr hsm]
      with w hw h₁ h₂
    rw [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
    refine hw.unique (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (X w : ℂ)).mul_right
      (Y w)).congr_fun ?_)
    intro n
    rw [h₂ n,h₁ n,smul_eq_mul,smul_eq_mul,mul_assoc]
  · have ht := (ContinuousLinearMap.apply ℂ H (j (project Q Y))).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B)
    have ht' := (j.toContinuousLinearMap.comp (project Q)).hasSum hs.of_norm.hasSum
    refine ht.unique (ht'.congr_fun fun n => ?_)
    symm
    change j (project Q ((n.factorial : ℂ)⁻¹ • Z n)) =
      (n.factorial : ℂ)⁻¹ • (B^n) (j (project Q Y))
    rw [map_smul,map_smul,hZ]

theorem exponential (h : Multiplier M j c X) (hX : ∀ w, |X w| ≤ c) :
    Multiplier M j (exp c) (fun w => exp (X w)) := by
  obtain ⟨B,hm,hs,hb,ha⟩ := h
  refine ⟨NormedSpace.exp B,?_,hs.exp,operator_bound B hb,lift_series hX B ha⟩
  have hc : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra,← M.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  exact hc.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B)
    (.of_forall fun s => sum_mem fun n _ => SMulMemClass.smul_mem _ (pow_mem hm n))

end Multiplier

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
