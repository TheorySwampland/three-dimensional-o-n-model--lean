module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Rigid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular

/-!
# Magnetic cells on an arbitrary cluster law

Use only the Euclidean invariance of the single cluster law.
The physical cell scale is kept in the two radii.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation
open Scaling.Transformation.Similarity (rigid rigid_apply rigid_law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest} {k : ℝ} {r s : ℕ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} {I : Set Site} {b : Point 2}
    {X : Field 2 → ℝ}

def motion (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (b : Point 2)
    (ω : Field 2) := ω.comp (rigid Q hQ b)

theorem preserves (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : μ ∈ clusterLaws ν S p) (hQ : Q.transpose * Q = 1) (b : Point 2) :
    MeasurePreserving (motion Q hQ b) μ.toMeasure μ.toMeasure := by
  obtain ⟨M,W,hw⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp h
  have hm := FirstZero.cluster_regular hν hS hp h
  exact ⟨((rigid Q hQ b).precomp ℝ).continuous.measurable,
    congrArg ProbabilityMeasure.toMeasure (rigid_law Q hQ b hm hw)⟩

theorem localized (hQ : Q.transpose * Q = 1) {U : Set (Point 2)}
    (hX : Measurable[information (region Q b k I)] X)
    (hu : ∀ y ∈ cells I, k • y ∈ U) :
    Measurable[information U] (X ∘ motion Q hQ b) := by
  obtain ⟨g,hg,rfl⟩ := hX.exists_eq_measurable_comp
  let _ : MeasurableSpace (Field 2) := information U
  refine hg.comp (f := record (region Q b k I) ∘ motion Q hQ b) ?_
  refine Measurable.of_eval fun f => ?_
  change Measurable (fun ω : Field 2 => ω (rigid Q hQ b f.val))
  apply evaluate
  intro x hx
  rw [rigid_apply]
  refine f.property _ fun h => ?_
  obtain ⟨y,hy,he⟩ := h
  have he' := congrArg Q.transpose.mulVec (add_right_cancel
    (show k • Q.mulVec y + b = Q.mulVec x + b from he))
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hQ,
    Matrix.one_mulVec,Matrix.one_mulVec] at he'
  exact hx (he' ▸ hu y hy)

theorem local_inner (hQ : Q.transpose * Q = 1) (hk : 0 < k)
    (hi : I ⊆ (box r : Set Site)) (hX : Measurable[information (region Q b k I)] X) :
    Measurable[information (core (k * (1+(r:ℝ))))] (X ∘ motion Q hQ b) := by
  refine localized hQ hX fun y hy => ?_
  change ‖k • y‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left (cells_inner hi hy) hk.le

theorem local_outer (hQ : Q.transpose * Q = 1) (hk : 0 < k)
    (hi : I ⊆ (box s : Set Site)ᶜ) (hX : Measurable[information (region Q b k I)] X) :
    Measurable[information (outside (k * s))] (X ∘ motion Q hQ b) := by
  refine localized hQ hX fun y hy => ?_
  change _ ≤ ‖k • y‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left (cells_outer hi hy) hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
