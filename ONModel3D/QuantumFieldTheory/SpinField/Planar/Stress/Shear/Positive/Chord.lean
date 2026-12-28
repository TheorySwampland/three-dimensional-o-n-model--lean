module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Reflect
import UniqueCFT.Field.TwoPointGeometry

/-! A common perpendicular compares every angular chord to two
orthogonal ones. The coefficient uses the same normalization as
the single-shear square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


theorem common_perpendicular (u v : Direction) :
    ∃ w : Direction, u.val ⬝ᵥ w.val = 0 ∧ v.val ⬝ᵥ w.val = 0 := by
  obtain ⟨P, hP, hp⟩ := UniqueCFT.exists_orthogonal_of_dotProduct_eq u.val north.val
    (by rw [← radius_sq, ← radius_sq, u.property, north.property])
  have hQ : P.transpose.transpose * P.transpose = 1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.mp hP
  obtain ⟨w, hw, hn⟩ := common_north ⟨P.mulVec v.val, (radius_mulVec hP _).trans v.property⟩
  refine ⟨⟨P.transpose.mulVec w.val, (radius_mulVec hQ _).trans w.property⟩, ?_, ?_⟩
  · change u.val ⬝ᵥ P.transpose.mulVec w.val = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hp, hn]
  · change v.val ⬝ᵥ P.transpose.mulVec w.val = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    exact hw

theorem chord_norm (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) {u v : Direction} (ho : u.val ⬝ᵥ v.val = 0) :
    ‖contrast K Δ u v h‖ = Real.sqrt (shearSquare (K 4) Δ h / chordScale Δ) := by
  rw [← contrast_norm hc hh h1 ho, Real.sqrt_sq (norm_nonneg _)]

theorem contrast_le (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) :
    ‖contrast K Δ u v h‖ ≤ 2 * Real.sqrt (shearSquare (K 4) Δ h / chordScale Δ) := by
  obtain ⟨w,hu,hv⟩ := common_perpendicular u v
  have h := norm_sub_le (contrast K Δ u w h) (contrast K Δ v w h)
  rw [chord_norm hc hh h1 hu, chord_norm hc hh h1 hv, ← two_mul] at h
  simpa only [contrast, ← smul_sub, sub_sub_sub_cancel_right] using h

theorem shell_difference (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hh : 0 < h) (h1 : h < 1) (u v : Direction) :
    ‖shellState (magneticExtension K) Δ h u.val - shellState (magneticExtension K) Δ h v.val‖ ≤
      2 * h ^ 3 * Real.sqrt (shearSquare (K 4) Δ h / chordScale Δ) := by
  have hg := contrast_le hc hh h1 u v
  rw [contrast, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    at hg
  exact hg.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
