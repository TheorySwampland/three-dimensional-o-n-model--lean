module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeInput
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.GapBound
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointOS

/-! The Euclidean extraction used before the angular argument.
All estimates, all labels and the density family belong to the same
field law and the same mixed moment distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.OsterwalderSchraderAxiom

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N} {M : MomentFamily N}

structure JointMeshLimit (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : Spacing → SpinConfiguration N → Field N) (a : ℕ → Spacing)
    (μ : FieldLaw N) (M : MomentFamily N) : Prop where
  vanishing : Vanishing a
  convergence : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ
  nondegenerate : IsNondegenerate μ
  moments : RepresentsMoments μ M
  joint : JointConvergence ν a M jointFilter
  reflection : JointReflectionPositive M
  separated : JointSeparatedBound μ
  insertion : JointInsertionChainBound μ
  gap : JointGapBound μ
  density : ∃ K : Rotation.Kernel N, Rotation.Represents M K

theorem JointMeshLimit.os (h : JointMeshLimit ν F a μ M) (hν : ReflectedSpinInput ν)
    (hr : SeparatedRotations M) : IsOSMultiplet M :=
  h.joint.os_of_separated hν.reflected hν.critical.symmetric hν.positive hν.pressure
    h.vanishing h.moments hr

theorem ReflectedSpinInput.extract (hν : ReflectedSpinInput ν)
    (hF : IsLatticeField (varianceUnit ν hν.positive.twoPoint_nonneg) F)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N),
      StrictMono k ∧ JointMeshLimit ν F (a ∘ k) μ M := by
  obtain ⟨k,μ,M,hk,hv,hl,hd,hm,hj,hr⟩ :=
    exists_joint_nondegenerate_subseq hν.critical hν.positive hν.pressure hν.reflected hF a ha
  obtain ⟨i,hi⟩ := hν.source
  have hc := hi.limit hF hl
  obtain ⟨hsep,hins⟩ := hc.insertion hν.reflected hν.critical.symmetric hF hv hl
  exact ⟨k,μ,M,hk,hv,hl,hd,hm,hj,hr,hsep,hins,
    hc.gap_of_limit hν.reflected hν.critical.symmetric hF hv hl,
    hj.exists_separatedDensity hv hν.reflected hν.critical.symmetric hν.positive hi⟩

/-- Fix the spin law, all normalization units and the lattice maps
before quantifying over an arbitrary vanishing sequence. -/
theorem ReflectedSpinInput.arbitrary_mesh (hν : ReflectedSpinInput ν) :
    ∃ (z : Spacing → Spacing) (F : Spacing → SpinConfiguration N → Field N),
      IsLatticeField z F ∧ ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N),
          StrictMono k ∧ JointMeshLimit ν F (a ∘ k) μ M := by
  let z := varianceUnit ν hν.positive.twoPoint_nonneg
  have hF := isLatticeField (N := N) z
  exact ⟨z,latticeField z,hF,hν.extract hF⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
