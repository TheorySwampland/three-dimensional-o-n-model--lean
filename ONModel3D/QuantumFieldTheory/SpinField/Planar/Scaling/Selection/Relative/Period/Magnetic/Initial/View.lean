module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Polynomial
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Transport the exterior weight to a local field view by the
adjoint of measure-preserving composition. A pointwise inverse of
the field transformation is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical Metric
open Slot (Mass Local)
open Reference (Reader)
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (inner_toLp)
open scoped InnerProductSpace Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {v : Field 2 → Field 2} {Z : Field 2 → ℝ}

theorem transport (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    (hZ : MemLp Z 2 μ.toMeasure) :
    ∃ W : Field 2 → ℝ, MemLp W 2 μ.toMeasure ∧
      ∀ f : Field 2 → ℝ, MemLp f 2 μ.toMeasure →
        (∫ ω, f ω * W ω ∂μ.toMeasure) = ∫ ω, f (v ω) * Z ω ∂μ.toMeasure := by
  let V : Space μ →L[ℝ] Space μ := (Lp.compMeasurePreservingₗᵢ ℝ v hv).toContinuousLinearMap
  let W := V.adjoint (hZ.toLp Z)
  refine ⟨W,Lp.memLp W,fun f hf => ?_⟩
  have he : (∫ ω, f ω * W ω ∂μ.toMeasure) = ⟪hf.toLp f,W⟫_ℝ := by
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

theorem reader_square (μ : FieldLaw 2) (T : Reader A) (a : A) :
    MemLp (fun ω => (T.law ω).mass a) 2 μ.toMeasure := by
  refine MemLp.of_bound (T.measurable a).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg ((T.law ω).positive a).le]
  exact (T.law ω).le_one a

theorem coordinate_view (hw : Admissible F η d) {Y : A → Mass F u} {T : Reader A}
    (hr : Represents g η d Y T) (hm : FirstZero.RegularLaw μ) (a : A)
    (hv : MeasurePreserving v μ.toMeasure μ.toMeasure)
    {f : Mass F u → ℝ} (hf : Tested f) (hZ : MemLp Z 2 μ.toMeasure)
    (hp : ∀ p : Polynomial q,
      f (p.mass g hw) = ∫ ω, p.value (v ω) * Z ω ∂μ.toMeasure) :
    f (Y a) = ∫ ω, (T.law (v ω)).mass a * Z ω ∂μ.toMeasure := by
  obtain ⟨W,hW,he⟩ := transport hv hZ
  refine (coordinate hw hr hm a hf hW (fun p => ?_)).trans (he _ (reader_square μ T a))
  exact (hp p).trans (he _ (p.square hm)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
