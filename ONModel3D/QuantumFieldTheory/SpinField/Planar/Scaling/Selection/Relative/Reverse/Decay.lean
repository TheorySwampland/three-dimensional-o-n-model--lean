module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Prediction

/-! Use the ordinary posterior estimate for the moving formal
defect. The output norm may be weaker than the input norm. Only
the centered root test is charged at each degree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse.System

open Filter MvPowerSeries Reference Meet.Reading
open scoped Topology

variable {ι A : Type} [Fintype ι] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [AddCommGroup W] [Module (MvPowerSeries ι ℝ) W]
    {F : ι → MvPowerSeries ι ℝ} (R : System F E W)
    {B : Tests A E} {q : Letters A} {Q : Sample B q} (P : Prediction Q H)

theorem decays_of_prediction (he : ∀ f, R.predict f = P.step f)
    (hb : ∀ d, ∃ C ≥ (0 : ℝ), ∀ f, |coeff d (R.defect 0 (R.embed f))| ≤
      C * ‖P.view (f - Q.law f • B.one)‖) : R.Decays := by
  intro d f
  obtain ⟨C,hC,hu⟩ := hb d
  have hs (n : ℕ) : R.predict^[n] f = (P.step ^ n) f := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [Function.iterate_succ_apply',he,ih,pow_succ',mul_apply_eq_comp]
  have hm (n : ℕ) : Q.law ((P.step ^ n) f) = Q.law f := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,P.mean,ih]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one P.pos.le P.lt).mul_const
    (P.C * ‖f‖)).const_mul C
  rw [zero_mul,mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [Real.norm_eq_abs,hs]
  apply (hu _).trans
  rw [hm]
  exact mul_le_mul_of_nonneg_left (P.decay _ _) hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse.System
