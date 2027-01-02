module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Weight

/-! The weighted image law retains all polynomial moments and each compact
exponential bound. For the latter use twice the original test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square

open MeasureTheory Filter Network Network.Flow Finset Critical
open scoped Classical

variable {μ : FieldLaw 2} {H Z : Field 2 → ℝ}

variable {v : Field 2 → Field 2} {q : ℝ}

theorem integrable (hH : Moments μ H) (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    {f : Field 2 → ℝ} (hf : Continuous f) (hp : MemLp f 2 μ.toMeasure) :
    Integrable f ((tilt hH).map v).toMeasure := by
  rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hf.aestronglyMeasurable
    hv.measurable.aemeasurable,tilt_integrable]
  exact (density_square hH).integrable_mul (hp.comp_measurePreserving hv)

theorem bounded (hm : Bounded q μ) (hH : Moments μ H)
    (hv : MeasurePreserving v μ.toMeasure μ.toMeasure) : Bounded q ((tilt hH).map v) := by
  constructor
  · intro k f
    exact integrable hH hv (continuous_finsetProd _ fun _ _ => continuous_eval_const _)
      (Stress.Shear.Net.Law.memLp_product hm.products f)
  intro f hf
  have hm' : Supported q ((2:ℝ) • f) :=
    (tsupport_smul_subset_right (fun _ => (2:ℝ)) ⇑f).trans hf
  rw [memLp_two_iff_integrable_sq (continuous_eval_const f).abs.rexp.aestronglyMeasurable]
  apply integrable hH hv ((continuous_eval_const f).abs.rexp.pow 2)
  have he : (fun ω : Field 2 => Real.exp |ω f| ^ 2) =
      fun ω => Real.exp |ω ((2:ℝ) • f)| := by
    funext ω
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2),sq,← Real.exp_add,two_mul]
  change MemLp (fun ω : Field 2 => Real.exp |ω f| ^ 2) 2 μ.toMeasure
  rw [he]
  exact hm.exponential _ hm'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square
end
