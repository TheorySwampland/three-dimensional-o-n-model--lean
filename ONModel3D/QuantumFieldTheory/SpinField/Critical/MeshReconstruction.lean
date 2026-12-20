module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.MeshLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Nonzero
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.SpinLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Mirrors
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Rigidity

/-! Reconstruction on the extracted mesh and selection of a nonzero
real-time sequence using the same field normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.WightmanAxiom

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N} {M : MomentFamily N} {K : Rotation.Kernel N}

theorem JointMeshLimit.mirrors (h : JointMeshLimit ν F a μ M) (hν : ReflectedSpinInput ν) :
    Rotation.JointMirrors M :=
  Rotation.JointMirrors.of_joint h.joint hν.reflected hν.positive hν.pressure h.vanishing

theorem JointMeshLimit.reconstruct (h : JointMeshLimit ν F a μ M) (hν : ReflectedSpinInput ν)
    (hd : Rotation.ChartDensity M K)
    (hstep : ∀ k : ℕ, Rotation.PlaneInvariant K (2*k) → Rotation.SortedStrips K (2*k+2)) :
    ∃ W : JointDistribution 2 (Fin N), IsSpinLimit ν F a μ M W := by
  have hs := hd.separated h.joint hν.reflected.cubic hν.critical.symmetric hstep
  let V := Rotation.points ((h.mirrors hν).axis 0) hd h.moments
  obtain ⟨A⟩ := V.exists_insertion hd h.moments h.insertion
  obtain ⟨T,_⟩ := A.time_estimate hd h.moments h.gap
  exact Reconstruction.Chain.exists_spinLimit T hd (h.os hν hs) h.vanishing h.convergence
    h.nondegenerate h.moments

/-- Use reconstruction on each joint limit, including the one obtained
by applying the arbitrary-mesh result to the record radii. -/
theorem ReflectedSpinInput.qft_of_reconstruction (hν : ReflectedSpinInput ν)
    (hF : IsLatticeField (varianceUnit ν hν.positive.twoPoint_nonneg) F)
    (hχ : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * n ≤ susceptibility ν n)
    (hr : ∀ a μ M, JointMeshLimit ν F a μ M →
      ∃ W : JointDistribution 2 (Fin N), IsSpinLimit ν F a μ M W) :
    (∀ a : ℕ → Spacing, Vanishing a →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N) (W : JointDistribution 2 (Fin N)),
        StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ M W) ∧
    ∃ (a : ℕ → Spacing) (μ : FieldLaw N) (M : MomentFamily N) (W : JointDistribution 2 (Fin N)),
      IsSpinLimit ν F a μ M W ∧ HasNonzeroTwoPoint W := by
  have hmesh : ∀ a : ℕ → Spacing, Vanishing a →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N) (W : JointDistribution 2 (Fin N)),
        StrictMono k ∧ IsSpinLimit ν F (a ∘ k) μ M W := by
    intro a ha
    obtain ⟨k,μ,M,hk,hl⟩ := hν.extract hF a ha
    obtain ⟨W,hw⟩ := hr _ _ _ hl
    exact ⟨k,μ,M,W,hk,hw⟩
  exact ⟨hmesh,exists_nonzero_of_meshes hν.critical hF
    (HasCubicSymmetry.twoPoint hν.reflected.cubic) hχ hmesh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
