module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Geometry

/-! The physical vector of a local functional of the field on one side of the
plane. Its norm is the pair of the functional with its reflection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Selection.Letter.Packet.Field.Plane
open Recovery.Strong.Magnetic (info evaluate info_le)
open Recovery.Plane (future futureSpace mirror_preserving)
open Stress.Shear.Net (Space localSpace)
open Slice (complexify complexify_ae)
open scoped Topology ComplexInnerProductSpace

variable {Q : FieldLaw 2}

theorem future_of_local {Y : Space Q} {x : Point 2} {s : ℝ} (hs : s ≤ x 0)
    (hY : Y ∈ localSpace Q x s) : complexify Q Y ∈ futureSpace Q := by
  have hm : localSpace Q x s ≤ lpMeas ℝ ℝ (info future) 2 Q.toMeasure := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := Q.toMeasure) (info_le _))
    rintro P ⟨n,f,hf,hP⟩
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨fun ω => ∏ i, ω (f i),?_,hP⟩
    refine Measurable.stronglyMeasurable (Finset.measurable_fun_prod _ fun i _ => ?_)
    refine evaluate (hf i).1 fun y hy => ?_
    have h₁ := (QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex.normal_le_radius (y - x)).trans_lt ((hf i).2 y hy)
    have h₂ := (abs_lt.mp h₁).1
    rw [Pi.sub_apply] at h₂
    exact show 0 < y 0 by linarith only [h₂,hs]
  have h := mem_lpMeas_iff_aestronglyMeasurable.mp (hm hY)
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ?_
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h).congr (complexify_ae Y).symm

/-- The reflection of the field in the plane at time zero, on real
functionals. -/
theorem complexify_mirror {θ : Field 2 → Field 2} (hθ : MeasurePreserving θ Q.toMeasure Q.toMeasure)
    (Y : Space Q) : Lp.compMeasurePreservingₗᵢ ℂ θ hθ (complexify Q Y) =
      complexify Q (Lp.compMeasurePreservingₗᵢ ℝ θ hθ Y) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (complexify Q Y) hθ,
    hθ.quasiMeasurePreserving.ae_eq_comp (complexify_ae Y),
    complexify_ae (Lp.compMeasurePreservingₗᵢ ℝ θ hθ Y),
    Lp.coeFn_compMeasurePreserving Y hθ] with ω h₁ h₂ h₃ h₄
  refine h₁.trans (h₂.trans (Eq.trans ?_ h₃.symm))
  exact congrArg Complex.ofReal h₄.symm

theorem complexify_inner (X Y : Space Q) :
    ⟪complexify Q X,complexify Q Y⟫ = ((inner ℝ X Y : ℝ) : ℂ) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [complexify_ae X,complexify_ae Y] with ω h₁ h₂
  rw [h₁,h₂]
  simp [mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
