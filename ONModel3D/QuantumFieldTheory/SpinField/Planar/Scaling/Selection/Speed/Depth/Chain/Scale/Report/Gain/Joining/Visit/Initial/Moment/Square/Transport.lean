module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Compensate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Square.Bounded
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Use the adjoint of composition from the weighted image law.
The resulting exterior density is admissible for every local test at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square

open MeasureTheory Filter Network Network.Flow Finset Critical
open scoped Classical

variable {μ : FieldLaw 2} {H Z : Field 2 → ℝ}

open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (inner_toLp)
open scoped InnerProductSpace

variable {v : Field 2 → Field 2} {ν : FieldLaw 2} {q : ℝ}

theorem transfer (hv : MeasurePreserving v μ.toMeasure ν.toMeasure)
    (hZ : MemLp Z 2 μ.toMeasure) :
    ∃ W : Field 2 → ℝ, MemLp W 2 ν.toMeasure ∧
      ∀ f : Field 2 → ℝ, MemLp f 2 ν.toMeasure →
        (∫ ω, f ω * W ω ∂ν.toMeasure) = ∫ ω, f (v ω) * Z ω ∂μ.toMeasure := by
  let V : Space ν →L[ℝ] Space μ := (Lp.compMeasurePreservingₗᵢ ℝ v hv).toContinuousLinearMap
  let W := V.adjoint (hZ.toLp Z)
  refine ⟨W,Lp.memLp W,fun f hf => ?_⟩
  have he : (∫ ω, f ω * W ω ∂ν.toMeasure) = ⟪hf.toLp f,W⟫_ℝ := by
    rw [real_inner_comm,inner_toLp]
    exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  rw [he]
  unfold W
  rw [ContinuousLinearMap.adjoint_inner_right,inner_toLp]
  have hc : V (hf.toLp f) =ᵐ[μ.toMeasure] f ∘ v :=
    (Lp.coeFn_compMeasurePreserving (hf.toLp f) hv).trans
      (hv.quasiMeasurePreserving.ae hf.coeFn_toLp)
  refine integral_congr_ae ?_
  filter_upwards [hc] with ω h
  exact congrArg (· * Z ω) h

theorem transport (hm : Bounded q μ) (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    (hH : Moments μ H) (hZ : MemLp Z 2 μ.toMeasure) :
    ∃ ν : FieldLaw 2, Bounded q ν ∧ ∃ W : Field 2 → ℝ, MemLp W 2 ν.toMeasure ∧
      ∀ f : Field 2 → ℝ, MemLp f 2 ν.toMeasure →
        (∫ ω, f ω * W ω ∂ν.toMeasure) = ∫ ω, f (v ω) * (H ω * Z ω) ∂μ.toMeasure := by
  let ν := (tilt hH).map v
  have hv' : MeasurePreserving v (tilt hH).toMeasure ν.toMeasure := ⟨hv.measurable,rfl⟩
  obtain ⟨W,hW,he⟩ := transfer hv' (compensated hH hZ)
  exact ⟨ν,bounded hm hH hv,W,hW,fun f hf => (he f hf).trans (recover hH Z (f ∘ v))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving.Square
end
