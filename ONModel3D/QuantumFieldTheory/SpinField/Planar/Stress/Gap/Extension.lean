module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Channel

/-!
# Finite spin-two bounds from cubic closure

The seen component is fixed by magnetic tests on a band just above
three. To control its complement one needs closure only at degree three.
Both exponents and the original support radii are kept independent
until the final common choice of exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ p p' A : ℝ}
    {c : Part} {Q : Tests} {P : ∀ n : ℕ → ℕ, Local c n → Prop}

theorem Recognition.mono (h : Recognition ν Δ c p A P) (hp : p' ≤ p) :
    Recognition ν Δ c p' A P :=
  fun n hn Z hZ => h n hn Z (hZ.mono hp)

/-- A family of local stress representatives suffices when the
remainder vanishes on the given tests. -/
def Identified (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests) (Δ : ℝ)
    (c : Part) (p A : ℝ) : Prop :=
  Recognition ν Δ c p A (fun _ Z => Z.Invisible ν Q)

/-- The same positive savings exponent works for every admissible
observable, including sequences of observables whose supports grow. -/
theorem Identified.finite (h : Identified ν Q Δ c p A) (hp : 3 < p)
    (hcl : ClosedAt ν Q c 3) (hc : PredictionComparison IsBoundedObservable) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ η →
      (∃ C, FiniteComparison ν Δ c ε C) ∧ MeterBound ν Δ c ε := by
  obtain ⟨δ, hδ, hd⟩ := hcl.above (by norm_num) hc
  refine ⟨min (p - 3) δ, lt_min (sub_pos.mpr hp) hδ, fun ε hε hε' => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hε'
  have hr := Recognition.mono h (show 3 + ε ≤ p by linarith only [h₁])
  exact hr.comparison le_rfl (le_add_of_nonneg_right hε)
    (hd.mono (add_le_add_right h₂ _)) hc

end Gap

/-- Uniform finite lattice estimates with a common exponent for both
cubic types. No cubic closure hypothesis above degree three is needed. -/
theorem comparison_of_cubic_closure {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ : ℝ} {Q : Gap.Tests}
    (hc : Construction.PredictionComparison IsBoundedObservable)
    (hcl : ∀ c, Gap.ClosedAt ν Q c 3)
    (hi : ∀ c, ∃ p A, 3 < p ∧ Gap.Identified ν Q Δ c p A) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ η →
      (∃ C : ℝ, ∀ c, FiniteComparison ν Δ c ε C) ∧ ∀ c, MeterBound ν Δ c ε := by
  have hh (c : Part) : ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ η →
      (∃ C, FiniteComparison ν Δ c ε C) ∧ MeterBound ν Δ c ε := by
    obtain ⟨p, A, hp, h⟩ := hi c
    exact h.finite hp (hcl c) hc
  obtain ⟨η, hη, hD⟩ := hh .diagonal
  obtain ⟨θ, hθ, hF⟩ := hh .shear
  refine ⟨min η θ, lt_min hη hθ, fun ε hε he => ?_⟩
  obtain ⟨⟨D, hd⟩, hmd⟩ := hD ε hε (le_min_iff.mp he).1
  obtain ⟨⟨F, hf⟩, hmf⟩ := hF ε hε (le_min_iff.mp he).2
  refine ⟨⟨max D F, ?_⟩, ?_⟩
  · rintro (_ | _)
    · exact hd.mono_const (le_max_left _ _)
    · exact hf.mono_const (le_max_right _ _)
  · rintro (_ | _)
    · exact hmd
    · exact hmf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
