module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Event
import Mathlib.Tactic.Ring

/-! Two charges for each change of reference law. The logarithms
can be integrated on events involving every Gaussian coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {X b : ℝ} {V W : Finset Site}
    {A B I Z : Finset Label} {f g i z : Sample → ℝ}

theorem Reading.bound (ha : Reading ν X A f) (hb : Reading ν X B g)
    (hi : Reading ν X I i) (hz : Reading ν X Z z)
    (he : A ∩ B = I) (hu : A ∪ B ⊆ Z) : Estimate ν X (loss f g i z) 2 := by
  have hm : Measurable (loss f g i z) := ((ha.meas.add hb.meas).sub hi.meas).sub hz.meas
  have h := ha.cancel hb hi hz he hu
  have he : (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp 0) := by simp
  exact Estimate.unit (((ha.finite.add hb.finite).sub hi.finite).sub hz.finite)
    ((Dual.exp_of_lintegral hm (h.trans he)).2.trans Real.exp_zero)

private theorem ratio (X : ℝ) (hν : ResamplesWindow betaChi V ν) (d : Density V) :
    Estimate ν X (fun p => Real.log (d.ratio ν p.1)) 2 := by
  refine Estimate.unit ((spin_law X ν).integrable_comp_of_integrable (d.log_int ν)) ?_
  simp only [Real.exp_log (d.ratio_pos _ _)]
  rw [spin_integral X ν (d.continuous_ratio ν).measurable]
  let F : C(Pattern 2 V, ℝ) :=
    ⟨fun x => d.f x / windowDensity 2 V (betaChi, ν) x,
      d.f.continuous.div (windowDensity 2 V _).continuous fun _ => (windowDensity_pos _ _ _).ne'⟩
  change (∫ σ, observe F σ ∂ν.toMeasure) = 1
  rw [integral_windowDensity hν]
  refine Eq.trans ?_ d.mass
  exact integral_congr_ae (ae_of_all _ fun x =>
    div_mul_cancel₀ (d.f x) (windowDensity_pos betaChi ν x).ne')

theorem split_bound (X : ℝ) (hv : ResamplesWindow betaChi V ν)
    (hw : ResamplesWindow betaChi W ν) (s : Split ν V W b) (hb : 0 ≤ b) :
    Estimate ν X (fun p => info ν V W p.1) (b + 4) := by
  have h := ((Estimate.constant ν X hb).add (ratio X hv s.first)).add (ratio X hw s.second)
  rw [show b + 2 + 2 = b + 4 by ring] at h
  exact h.dominate ((spin_law X ν).integrable_comp_of_integrable (info_int ν V W))
    fun p => s.compare p.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
