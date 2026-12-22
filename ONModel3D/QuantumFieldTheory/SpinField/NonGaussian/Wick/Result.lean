module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Vacuum

/-! The two real-time conclusions for the planar field follow on the
given mesh, using the given joint reconstruction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom

variable {μ : FieldLaw 2} {S : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

/-- Each component detected at fourth order also creates a nonzero one-field vector. -/
theorem two_of_truncated (hW : IsWightmanMultiplet W) (h₄ : HasNonzeroTruncatedFourPoint W) :
    HasNonzeroTwoPoint (N := 2) W :=
  fun i => two_ne_zero_of_truncated (N := 2) hW i (h₄ i)

/-- The four ordered windows may be chosen separately for the two components. -/
theorem of_ordered (hm : RepresentsMoments μ S) (hw : IsJointWickPair S W)
    (hW : IsWightmanMultiplet W)
    (h₄ : ∀ i : Fin 2, ∃ f : Fin 4 → RealTest,
      (∀ j, HasCompactSupport (f j : Point 2 → ℝ)) ∧
      (∀ j x, x ∈ tsupport (f j : Point 2 → ℝ) → 0 < x 0) ∧
      (∀ j k, j < k → ∀ x y, x ∈ tsupport (f j : Point 2 → ℝ) →
        y ∈ tsupport (f k : Point 2 → ℝ) → x 0 < y 0) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) f ≠ 0) :
    HasNonzeroTruncatedFourPoint W ∧ HasNonzeroTwoPoint (N := 2) W := by
  have ht : HasNonzeroTruncatedFourPoint W := by
    intro i
    obtain ⟨f, hc, hp, ho, hne⟩ := h₄ i
    exact truncated_of_ordered hm hw i f hc hp ho hne
  exact ⟨ht, two_of_truncated hW ht⟩

/-- Strict negativity on the two coordinate directions suffices for both conclusions. -/
theorem of_component_negative (hm : RepresentsMoments μ S) (hw : IsJointWickPair S W)
    (hW : IsWightmanMultiplet W)
    (h₄ : ∀ (i : Fin 2) (f : Fin 4 → RealTest), IsQuartet f →
      fourthCumulant μ (EuclideanSpace.single i 1) f < 0) :
    HasNonzeroTruncatedFourPoint W ∧ HasNonzeroTwoPoint (N := 2) W := by
  have ht : HasNonzeroTruncatedFourPoint W := fun i => truncated_of_negative hm hw i (h₄ i)
  exact ⟨ht, two_of_truncated hW ht⟩

/-- Apply the fixed-direction conclusion to the two unit coordinate vectors
of this same spin limit. There is no further subsequence selection. -/
theorem of_strict_deficit {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
    (hl : IsSpinLimit ν F a μ S W) (hd : HasStrictDeficit ν F a μ) :
    HasNonzeroTruncatedFourPoint W ∧ HasNonzeroTwoPoint (N := 2) W := by
  apply of_component_negative hl.moments hl.wick hl.wightman
  intro i f hf
  exact (hd (EuclideanSpace.single i 1)
    ((PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) i 1).trans norm_one) f hf).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
