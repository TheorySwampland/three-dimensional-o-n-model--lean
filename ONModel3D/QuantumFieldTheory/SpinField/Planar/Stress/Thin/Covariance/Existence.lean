module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Lower

/-! # Existence of the radial profile along any pin field limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ} {P : FieldLaw 1}

/-- Work first with a displacement function to keep the smoothed point
limits available along with the radial identity. -/
theorem regular_of_limit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q P) :
    ∃ (G : Point 2 → ℝ) (B : ℝ), Regular P unit G ∧ Radial P (profile G) B := by
  obtain ⟨B,hB,hb⟩ := pair_decay hν ht
  obtain ⟨C,hC,hb',h⟩ := density hν hq hl hB.le
    (fun n => hb (s n) (hs n)) (fun n => D_nonneg hν ht (hs n))
  obtain ⟨G,he,hreg⟩ := regular h hl.moment hC hB.le (hb'.mono fun _ hz => hz.2)
  exact ⟨G, B, hreg, radial hreg he hB.le hb'⟩

theorem radial_of_limit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q P) :
    ∃ (C : ℝ → ℝ) (B : ℝ), Radial P C B ∧ Axis C := by
  obtain ⟨G,B,hG,hR⟩ := regular_of_limit hν ht hs hq hl
  exact ⟨profile G,B,hR,hG.axis hl.moment⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
