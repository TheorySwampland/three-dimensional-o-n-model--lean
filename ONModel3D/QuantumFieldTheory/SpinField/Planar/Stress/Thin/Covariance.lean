module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Point

/-! # Radial covariance and moving point limits for the pin field

Both the kernel of the field pairing and the limit obtained by reading
any separated sequence of lattice sites are determined by the same
continuous profile. The profile obeys point reflection positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ} {P : FieldLaw 1}

/-- The scale is the one of the given weak limit, with no additional extraction. -/
theorem of_limit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q P) :
    ∃ (C : ℝ → ℝ) (B : ℝ), Radial P C B ∧ Axis C ∧
      ∀ (i : ℕ → Site) (z : Point 2), z ≠ 0 →
        Tendsto (fun n => Law.point (q n) (i n)) atTop (𝓝 z) →
        Tendsto (fun n => (q n : ℝ) * D ν (s n) (i n)) atTop (𝓝 (C (Interaction.radius z))) := by
  obtain ⟨G,B,hG,hR⟩ := regular_of_limit hν ht hs hq hl
  refine ⟨profile G,B,hR,hG.axis hl.moment,?_⟩
  intro i z hz hi
  rw [hG.on_ray]
  exact hG.moving hν ht hs hq hl hz hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
