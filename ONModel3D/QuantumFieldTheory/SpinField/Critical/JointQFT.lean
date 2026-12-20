module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.MeshReconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.ChartDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngularStep

/-! From the lattice estimates to a joint QFT with one field law, one
moment family and one physical representation per extracted mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory QFTInfra.WightmanAxiom

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N} {M : MomentFamily N}

theorem JointMeshLimit.spinLimit (h : JointMeshLimit ν F a μ M) (hν : ReflectedSpinInput ν) :
    ∃ W : JointDistribution 2 (Fin N), IsSpinLimit ν F a μ M W := by
  obtain ⟨_,h₀⟩ := h.density
  have hr := h.mirrors hν
  obtain ⟨_,hd⟩ := h₀.exists_chart h.moments hr h.separated
  exact h.reconstruct hν hd (hd.sorted h.moments hr h.insertion)

theorem ReflectedSpinInput.qft (hν : ReflectedSpinInput ν)
    (hχ : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * n ≤ susceptibility ν n) :
    ∃ (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N),
      IsCriticalSpinState ν ∧ IsLatticeField z F ∧
      (∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
          StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ S W) ∧
      ∃ (a : ℕ → Spacing) (μ : FieldLaw N) (S : MomentFamily N) (W : JointDistribution 2 (Fin N)),
        IsSpinLimit ν F a μ S W ∧ HasNonzeroTwoPoint W := by
  let z := varianceUnit ν hν.positive.twoPoint_nonneg
  have hF := isLatticeField (N := N) z
  exact ⟨z,latticeField z,hν.critical,hF,hν.qft_of_reconstruction hF hχ
    (fun _ _ _ h => h.spinLimit hν)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
