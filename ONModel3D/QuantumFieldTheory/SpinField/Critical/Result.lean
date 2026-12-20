module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarQFT
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Scalar.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ZeroPhase

/-! The critical spin field. In three or more components the state is
selected from strictly smaller inverse temperatures. Its purity and
the growth of its susceptibility are proved at the prescribed threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.WightmanAxiom

theorem IsLowerLimit.qft {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hν : IsLowerLimit ν) (hn : 3 ≤ N.val) :
    ∃ (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
          StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ S W) ∧
      ∃ (a : ℕ → Spacing) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
        IsSpinLimit ν F a μ S W ∧ HasNonzeroTwoPoint W := by
  have h := zeroPhase_of_three hn
  have hn' : 2 ≤ N.val := by omega
  exact (hν.spinInput hn' h (hν.pure h)).qft (hν.linear hn' h)

/-- All components, every mixed word and both branches use the same
critical state and lattice normalization. -/
theorem exists_nonzero_qft_limit (N : ℕ+) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration N → Field N),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
          StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ S W) ∧
      ∃ (a : ℕ → Spacing) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
        IsSpinLimit ν F a μ S W ∧ HasNonzeroTwoPoint W := by
  by_cases h₁ : N.val = 1
  · have he : N = 1 := PNat.eq h₁
    subst N
    exact exists_nonzero_qft_limit_one
  by_cases h₂ : N.val = 2
  · have he : N = 2 := PNat.eq h₂
    subst N
    exact exists_nonzero_qft_limit_two
  obtain ⟨ν,hν⟩ := exists_lowerLimit N
  have hp := N.pos
  exact ⟨ν,hν.qft (by omega)⟩

/-- Reusable Euclidean extraction on a prescribed vanishing mesh.
The labels use one law and one common strictly increasing subsequence. -/
theorem exists_euclidean_mesh (N : ℕ+) :
    ∃ (ν : ProbabilityMeasure (SpinConfiguration N)) (z : Spacing → Spacing)
      (F : Spacing → SpinConfiguration N → Field N),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (S : MomentFamily N),
          StrictMono k ∧ Vanishing (a ∘ k) ∧
          HasFieldLimit Filter.atTop (fun j => ν.map (F ((a ∘ k) j))) μ ∧
          IsNondegenerate μ ∧ RepresentsMoments μ S ∧
          QFTInfra.OsterwalderSchraderAxiom.IsOSMultiplet S := by
  obtain ⟨ν,z,F,hν,hF,he,_⟩ := exists_nonzero_qft_limit N
  refine ⟨ν,z,F,hν,hF,fun a ha => ?_⟩
  obtain ⟨k,μ,S,_,hk,hl⟩ := he a ha
  exact ⟨k,μ,S,hk,hl.mesh,hl.convergence,hl.nondegenerate,hl.moments,hl.os⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
