module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Trim
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! A real square-integrable plane reading is recovered from the averaged bounded cutoffs on the vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory
open Recovery.Plane (space vacuum vacuum_ae)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian.Charge.Truncation (clip continuous_clip clip_eq abs_clip_le)
open scoped Topology

variable {Q : FieldLaw 2} {Y : space Q} {X : Field 2 → ℝ}

theorem trim_vacuum_tendsto (hX : Measurable[zeroRecord] X)
    (hR : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hlarge : Tendsto c atTop atTop) :
    Tendsto (fun n => (trim Q hX (hc n)).multiplier (vacuum Q)) atTop (𝓝 Y) := by
  let v (n : ℕ) := (trim Q hX (hc n)).multiplier (vacuum Q)
  have hv (n : ℕ) : ⇑(v n).val =ᵐ[Q.toMeasure] fun w => (clip (c n) (X w) : ℂ) := by
    filter_upwards [(trim Q hX (hc n)).multiplier_apply (vacuum Q),vacuum_ae Q] with w hw he
    change (v n).val w = _ at hw
    rw [hw,he,mul_one]
    rfl
  have hM : MemLp X 2 Q.toMeasure := (Lp.memLp Y.val).re.ae_eq
    (hR.mono fun w hw => by simp only [RCLike.re_eq_complex_re,hw,Complex.ofReal_re])
  have hD (n : ℕ) : dist (v n) Y ^ 2 = ∫ w, (clip (c n) (X w) - X w)^2 ∂Q.toMeasure :=
    Recovery.Plane.Embedding.Local.cost (hv n) hR
  have ht : Tendsto (fun n => ∫ w, (clip (c n) (X w) - X w)^2 ∂Q.toMeasure) atTop (𝓝 0) := by
    rw [← integral_zero (μ := Q.toMeasure) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun w => 4 * X w ^ 2)
      (fun n => (((continuous_clip (c n)).comp_aestronglyMeasurable hM.aestronglyMeasurable).sub
        hM.aestronglyMeasurable).pow 2) (hM.integrable_sq.const_mul _) (fun n => ?_) ?_
    · refine .of_forall fun w => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (clip (c n) (X w) - X w),← sq_abs (X w)]
      have hb : |clip (c n) (X w) - X w| ≤ 2 * |X w| :=
        (abs_sub _ _).trans (by linarith only [abs_clip_le (hc n).le (X w)])
      exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by rw [mul_pow]; norm_num)
    · refine .of_forall fun w => tendsto_const_nhds.congr' ?_
      filter_upwards [hlarge.eventually_ge_atTop |X w|] with n hn
      rw [clip_eq hn,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [← hD,Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using ht.sqrt

variable {C : ℂ → space Q →L[ℂ] space Q} {χ : ℝ → ℝ}
    (h : Clock C (vacuum Q)) (hχ : Continuous χ) (hc : HasCompactSupport χ)

theorem average_vacuum (B : space Q →L[ℂ] space Q) :
    average h hχ hc B (vacuum Q) = ∫ s : ℝ, χ s • C (s : ℂ) (B (vacuum Q)) := by
  rw [average_apply]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  simp only [mul_apply_eq_comp,h.fixed (z := -(s : ℂ)) (by simp)]
  rfl

include h hχ hc in
private theorem integral_clock (x : space Q) : Integrable (fun s : ℝ => χ s • C (s : ℂ) x) :=
  (hχ.smul (h.real_strong x)).integrable_of_hasCompactSupport
    (hc.smul_right (f' := fun s : ℝ => C (s : ℂ) x))

include h hχ hc in
private theorem norm_integral_clock_sub (x y : space Q) :
    ‖(∫ s : ℝ, χ s • C (s : ℂ) x) - ∫ s : ℝ, χ s • C (s : ℂ) y‖ ≤
      (∫ s : ℝ, ‖χ s‖) * ‖x-y‖ := by
  rw [← integral_sub (integral_clock h hχ hc x) (integral_clock h hχ hc y),← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hχ.integrable_of_hasCompactSupport hc).norm.mul_const _)
    (.of_forall fun s => ?_)
  change ‖χ s • C (s : ℂ) x - χ s • C (s : ℂ) y‖ ≤ ‖χ s‖ * ‖x - y‖
  rw [← smul_sub (χ s) (C (s : ℂ) x) (C (s : ℂ) y),← map_sub (C (s : ℂ)) x y,norm_smul]
  exact mul_le_mul_of_nonneg_left
    (((C (s : ℂ)).le_of_opNorm_le (h.bound (by simp)) _).trans_eq (one_mul _)) (norm_nonneg _)

theorem average_vacuum_limit (hX : Measurable[zeroRecord] X)
    (hR : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    (c : ℕ → ℝ) (hc' : ∀ n, 0 < c n) (hlarge : Tendsto c atTop atTop) :
    Tendsto (fun n => average h hχ hc (trim Q hX (hc' n)).multiplier (vacuum Q))
      atTop (𝓝 (∫ s : ℝ, χ s • C (s : ℂ) Y)) := by
  simp only [average_vacuum h hχ hc]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (trim_vacuum_tendsto hX hR c hc' hlarge)).const_mul
    (∫ s : ℝ, ‖χ s‖)
  rw [mul_zero] at ht
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun n => norm_integral_clock_sub h hχ hc _ _) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
