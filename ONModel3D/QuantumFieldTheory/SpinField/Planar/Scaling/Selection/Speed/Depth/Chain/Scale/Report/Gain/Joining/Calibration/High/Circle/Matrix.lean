module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Direct

/-! When the traced matrix is the Gram pairing, the feedback on
sampled vectors is determined by the right inverse of the chain. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open scoped Classical

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [CommRing J] [Algebra ℝ J]
    (t : Mark.Trace ι J)

variable {A : (ι → ℝ) → (κ → ℝ) →L[ℝ] κ → ℝ} {x y : (ι → ℝ) → κ → ℝ}

theorem sampled_matrix (hA : AnalyticAt ℝ A 0) (hx : AnalyticAt ℝ x 0) :
    sampled t (fun z => A z (x z)) = t.matrix A (sampled t x) := by
  funext i
  let p := (ContinuousLinearMap.proj i : (κ → ℝ) →L[ℝ] ℝ)
  have hp : AnalyticAt ℝ (fun z => p.comp (A z)) 0 :=
    ((ContinuousLinearMap.compL ℝ (κ → ℝ) (κ → ℝ) ℝ p).analyticAt _).comp hA
  exact sampled_form t hp hx

theorem sampled_solve {V : Type} [AddCommGroup V] [Module J V]
    (B : Mark.Chain κ J V) (hA : AnalyticAt ℝ A 0) (hx : AnalyticAt ℝ x 0)
    (he : t.matrix A = B.gram) (h : ∀ᶠ z in 𝓝 0, A z (x z) = y z) :
    sampled t x = B.D (sampled t y) := by
  have ht : sampled t y = B.gram (sampled t x) := by
    rw [← he,← sampled_matrix t hA hx]
    exact funext fun i => t.congr (h.mono fun z hz => congrFun hz.symm i)
  rw [ht]
  exact (Letter.Period.Magnetic.Pole.input_exact B _).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
