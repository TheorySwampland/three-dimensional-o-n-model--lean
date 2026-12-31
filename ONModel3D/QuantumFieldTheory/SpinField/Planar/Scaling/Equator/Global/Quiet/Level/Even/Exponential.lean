module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.FieldSource
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tame.Average
import Mathlib.Tactic.Positivity

/-! At a common Gaussian tail scale, convergence of real readings in mean square implies mean-square convergence of both exponential signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical Filter MeasureTheory Real
open scoped Topology

variable {Q : FieldLaw 2} {σ : ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    {Z : ℕ → Lp ℝ 2 Q.toMeasure}

theorem tame_reading {c Δ : ℝ} (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hσ : 0 < σ)
    {f : RealTest} (hf : Collision.Window f) (hb : ‖reading hu f‖ ≤ σ) :
    Tame Q.toMeasure rate σ (reading hu f) := by
  refine (window_tame hu hr hσ hf ?_).congr (reading_ae hu f).symm
  rw [← reading_sq hu]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

theorem tame_limit (hz : ∀ n, Tame Q.toMeasure rate σ (Z n))
    (ht : Tendsto Z atTop (𝓝 X)) : Tame Q.toMeasure rate σ X := by
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  exact Tame.limit (Z := fun n => Z (j n)) (fun _ => hz _) (Lp.aestronglyMeasurable X) hj

theorem negative (hx : Tame Q.toMeasure rate σ X) : Tame Q.toMeasure rate σ (⇑(-X)) := by
  have hh : Tame Q.toMeasure rate σ (fun w => -X w) :=
    ⟨hx.measurable.neg,by simpa only [neg_div,neg_sq] using hx.integrable,
      by simpa only [neg_div,neg_sq] using hx.bound⟩
  exact hh.congr (Lp.coeFn_neg X).symm

def exponential (hσ : 0 < σ) (X : Lp ℝ 2 Q.toMeasure)
    (hx : Tame Q.toMeasure rate σ X) : Lp ℝ 2 Q.toMeasure :=
  (hx.exp_mem rate_pos hσ).toLp _

private theorem exp_ae (hσ : 0 < σ) (hx : Tame Q.toMeasure rate σ X) :
    ⇑(exponential hσ X hx) =ᵐ[Q.toMeasure] fun w => exp (X w) :=
  (hx.exp_mem rate_pos hσ).coeFn_toLp

private theorem exp_dist (hσ : 0 < σ)
    (hx : Tame Q.toMeasure rate σ X) (hy : Tame Q.toMeasure rate σ Y)
    {d : ℝ} (hd : 0 < d) (hb : ‖X-Y‖ ≤ d) :
    ‖exponential hσ X hx - exponential hσ Y hy‖^2 ≤ 4*d*exp (4*(σ^2/(2*rate))) := by
  rw [norm_sq_sub_eq]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (Tame.compare rate_pos hσ hx hy ((Lp.memLp X).sub (Lp.memLp Y)) hd ?_)
  · filter_upwards [exp_ae hσ hx,exp_ae hσ hy] with w hw hw'
    rw [hw,hw']
  · rw [← norm_sq_sub_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _

private theorem exp_limit (hσ : 0 < σ) (hz : ∀ n, Tame Q.toMeasure rate σ (Z n))
    (hx : Tame Q.toMeasure rate σ X) (ht : Tendsto Z atTop (𝓝 X)) :
    Tendsto (fun n => exponential hσ (Z n) (hz n)) atTop (𝓝 (exponential hσ X hx)) := by
  let d := fun n => ‖Z n - X‖ + 1/((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [zero_add] using (tendsto_iff_norm_sub_tendsto_zero.mp ht).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (hd.const_mul (4:ℝ)).mul_const (exp (4*(σ^2/(2*rate))))
  rw [mul_zero,zero_mul] at hl
  have he := squeeze_zero (fun n => sq_nonneg _)
    (fun n => exp_dist (d := d n) hσ (hz n) hx (by unfold d; positivity)
      (le_add_of_nonneg_right (by positivity))) hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using he.sqrt

/-- The even exponential as a real square-integrable function. -/
def image (hσ : 0 < σ) (X : Lp ℝ 2 Q.toMeasure) (hx : Tame Q.toMeasure rate σ X) :
    Lp ℝ 2 Q.toMeasure :=
  (2:ℝ)⁻¹ • (exponential hσ X hx + exponential hσ (-X) (negative hx))

theorem image_ae (hσ : 0 < σ) (hx : Tame Q.toMeasure rate σ X) :
    ⇑(image hσ X hx) =ᵐ[Q.toMeasure] fun w => cosh (X w) := by
  unfold image
  filter_upwards [Lp.coeFn_smul (2:ℝ)⁻¹
    (exponential hσ X hx + exponential hσ (-X) (negative hx)),
    Lp.coeFn_add (exponential hσ X hx) (exponential hσ (-X) (negative hx)),
    exp_ae hσ hx,exp_ae hσ (negative hx),Lp.coeFn_neg X] with w hw ha hh ht hn
  rw [hw,Pi.smul_apply,ha,Pi.add_apply,hh,ht,hn,Pi.neg_apply,smul_eq_mul,cosh_eq,div_eq_inv_mul]

theorem image_limit (hσ : 0 < σ) (hz : ∀ n, Tame Q.toMeasure rate σ (Z n))
    (hx : Tame Q.toMeasure rate σ X) (ht : Tendsto Z atTop (𝓝 X)) :
    Tendsto (fun n => image hσ (Z n) (hz n)) atTop (𝓝 (image hσ X hx)) :=
  ((exp_limit hσ hz hx ht).add
    (exp_limit hσ (fun n => negative (hz n)) (negative hx) ht.neg)).const_smul ((2:ℝ)⁻¹)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
