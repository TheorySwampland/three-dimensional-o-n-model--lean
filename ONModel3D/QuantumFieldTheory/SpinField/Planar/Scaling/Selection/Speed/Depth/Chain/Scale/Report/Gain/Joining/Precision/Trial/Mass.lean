module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Ratio

/-! A signed test on the microscopic record is a finite linear
combination of point indicators. Convert the exact record masses
before integrating the signed test over the original spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open Shield.Raw (marginal)
open Shield.Frontier (Bounded)
open UniqueCFT.Report (Law)
open scoped Classical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (a : Growth.Private.Volume ν B U m)

theorem bare_mass (w : a.State) :
    marginal a.base w = ∫ σ, (a.book.law (read a.region σ)).mass w ∂ν.toMeasure := by
  let f (x : a.State) : ℝ := if w = x then 1 else 0
  have hf : Bounded (fun x : Pattern 2 a.region × a.State => f x.2) := by
    refine ⟨(measurable_of_finite f).comp measurable_snd,?_,?_⟩ <;>
      intro x <;> unfold f <;> split <;> simp
  have he := ((Shield.Raw.display a.base).law f).symm.trans (a.sample.mean _ hf)
  simpa only [f,Law.mean,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] using he

theorem bare_mean (g : a.State → ℝ) :
    (∑ w, marginal a.base w * g w) =
      ∫ σ, (a.book.law (read a.region σ)).mean g ∂ν.toMeasure := by
  have hi (w : a.State) :
      Integrable (fun σ => (a.book.law (read a.region σ)).mass w) ν.toMeasure := by
    have hb : Bounded (fun σ => (a.book.law (read a.region σ)).mass w) :=
      ⟨(Shield.Raw.measurable_law a.rows w).comp a.sample.measurable,
        fun _ => (Law.positive _ _).le,fun _ => Law.le_one _ _⟩
    exact hb.integrable _
  unfold Law.mean
  rw [integral_finsetSum _ (fun w _ => (hi w).mul_const (g w))]
  exact Finset.sum_congr rfl fun w _ => by rw [bare_mass,integral_mul_const]

theorem record_ratio (d : a.State → ℝ) (hd : ∀ x, a.tilt.factor x = d x.2) (g : a.State → ℝ) :
    (∑ w, a.experiment.mass w * g w) =
      (∑ w, marginal a.base w * (d w * g w)) / denominator a d := by
  change (∑ w, marginal a.weight w * g w) = _
  rw [← a.display.law g,integral_tilted]
  simp only [Real.exp_log (a.tilt.positive _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  simp only [hd]
  rw [denominator,← (Shield.Raw.display a.base).law d,
    ← (Shield.Raw.display a.base).law (fun w => d w * g w)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
