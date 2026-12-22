module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.SignedWindow
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointQFT

/-! Reconstruction at a fixed spin law. In particular, the law need
not be a Gibbs state at the onset of spontaneous magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical MeasureTheory Filter QFTInfra.WightmanAxiom
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N} {M : MomentFamily N}

/-- Lattice hypotheses used to construct the joint scaling limit.
Stationarity is part of reflection positivity. -/
structure Input (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  symmetric : IsSpinSymmetric ν
  reflected : IsReflectionPositiveState ν.toMeasure
  positive : HasPositiveSpinMoments ν
  pressure : HasComponentPressure ν
  source : ∃ i : Fin N, LatticeSourceEstimate ν i

/-- The Euclidean estimates hold along the very sequence on which
the random fields have a weak limit. -/
theorem Input.joint_of_weak (h : Input ν)
    (hF : IsLatticeField (varianceUnit ν h.positive.twoPoint_nonneg) F)
    (ha : Vanishing a) (hw : Tendsto (fun j => ν.map (F (a j))) atTop (𝓝 μ)) :
    ∃ M : MomentFamily N, JointMeshLimit ν F a μ M := by
  have ht : IsTranslationInvariant ν := h.reflected.stationary
  have hl := h.pressure.fieldLimit_of_weak ht hF hw
  obtain ⟨M,hm,hj⟩ := exists_joint_limit ht h.positive h.pressure hF hl
  obtain ⟨i,hi⟩ := h.source
  have hc := hi.limit hF hl
  obtain ⟨hsep,hins⟩ := hc.insertion h.reflected h.symmetric hF ha hl
  exact ⟨M,ha,hl,nondegenerate h.reflected h.symmetric hF ha hl,hm,hj,
    hj.positive (timeReflection_of_axis (h.reflected.axis 0 0)) h.reflected.cubic,
    hsep,hins,hc.gap_of_limit h.reflected h.symmetric hF ha hl,
    hj.exists_separatedDensity ha h.reflected h.symmetric h.positive hi⟩

/-- Reconstruct the Wightman multiplet from this very moment family.
There is no new choice of mesh or Euclidean law. -/
theorem spinLimit (h : JointMeshLimit ν F a μ M)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) :
    ∃ W : JointDistribution 2 (Fin N), IsSpinLimit ν F a μ M W := by
  obtain ⟨_,h₀⟩ := h.density
  have hm := Rotation.JointMirrors.of_joint h.joint hr hp he h.vanishing
  obtain ⟨_,hd⟩ := h₀.exists_chart h.moments hm h.separated
  have hrot := hd.separated h.joint hr.cubic hs (hd.sorted h.moments hm h.insertion)
  have hos := h.joint.os_of_separated hr hs hp he h.vanishing h.moments hrot
  let V := Rotation.points (hm.axis 0) hd h.moments
  obtain ⟨A⟩ := V.exists_insertion hd h.moments h.insertion
  obtain ⟨T,_⟩ := A.time_estimate hd h.moments h.gap
  exact Reconstruction.Chain.exists_spinLimit T hd hos h.vanishing h.convergence
    h.nondegenerate h.moments

/-- Pick just one subsequence, at the weak compactness step. Keep the
joint Euclidean estimates available together with the OS and Wightman data. -/
theorem Input.extract (h : Input ν)
    (hF : IsLatticeField (varianceUnit ν h.positive.twoPoint_nonneg) F)
    (a : ℕ → Spacing) (ha : Vanishing a) :
    ∃ (k : ℕ → ℕ) (μ : FieldLaw N) (M : MomentFamily N) (W : JointDistribution 2 (Fin N)),
      StrictMono k ∧ JointMeshLimit ν F (a ∘ k) μ M ∧ IsSpinLimit ν F (a ∘ k) μ M W := by
  obtain ⟨k,μ,hk,hw⟩ := exists_weak_subseq_of_nonneg h.reflected.stationary hF a
  obtain ⟨M,hj⟩ := h.joint_of_weak hF (ha.subseq hk) hw
  obtain ⟨W,hw'⟩ := spinLimit hj h.reflected h.symmetric h.positive h.pressure
  exact ⟨k,μ,M,W,hk,hj,hw'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
