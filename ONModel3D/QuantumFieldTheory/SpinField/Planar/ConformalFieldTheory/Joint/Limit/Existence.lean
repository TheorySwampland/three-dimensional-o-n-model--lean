module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Quad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Tensor

/-!
# Existence of the split joint kernel

Every limit of joint lattice words allows both point splittings against
arbitrary other insertions, hence its magnetic words determine it. The
spins, the bond current and the fixed local tensor therefore converge
together along the whole range of small spacings. The limit extends the
given current and stress kernels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Current.Lattice (SpinPairMeasurement IsLatticeCurrent)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ Cj Bj Bt : ℝ} {P : Current.Mixed}
    {L : Current.Insertion} {Q : ScalarStressKernel 2 (Fin 2)} {T : Stress.Insertion}
    {D : Calibration} {u : Part → ℝ} {a : ℕ → Spacing} {G : Mixed}

namespace Limit

/-- All labels are tame for the calibrated tensor. -/
theorem tameLabels (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hL : IsLatticeStressTensor ν S z μ K Δ Bt Q T D)
    (hu : HasConstantNormalization ν S z Δ Bt Q T D u) :
    TameLabels z (localTensor Δ Bt z D u) := fun _ hb l =>
  Joint.Compact.tame_joint hν hS h (isLocalTensor Δ Bt z D u hν)
    (Joint.Compact.tensorBound_localTensor hν hS h hL hu) hb l

/-- The words with spins alone have the magnetic limit. -/
theorem IsLimit.magnetic {U : LocalTensor} {n : ℕ} (hG : IsLimit ν z U a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) : G n (spin ∘ l) x = K n l x := by
  refine tendsto_nhds_unique (hG.tendsto (spin ∘ l) hx (cells ha x))
    ((spinKernelLimit_of_conformal hν hS h n l x hx a ha _ (cells ha x)).congr fun k => ?_)
  exact (Current.Lattice.Bound.latticeCorrelation_spin ν z (a k) l _).symm

/-- Every joint limit is determined by magnetic pairs. -/
theorem IsLimit.resolved (hG : IsLimit ν z (localTensor Δ Bt z D u) a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hJ : IsLatticeCurrent ν S z μ K Δ Cj P L) (hB : SpinPairMeasurement ν K Δ Cj Bj P)
    (hL : IsLatticeStressTensor ν S z μ K Δ Bt Q T D)
    (hu : HasConstantNormalization ν S z Δ Bt Q T D u) : Resolved K Δ Bj Bt G := by
  have hU := isLocalTensor Δ Bt z D u hν
  refine ⟨fun n l x hx => hG.magnetic ha hν hS h l hx, fun n l x hx π => hG.permute ha l hx π,
    fun n l x hx i => hG.linear ha hU spin_linear l i hx,
    fun n l x hx i => hG.linear ha hU axial_linear l i hx,
    fun n l x hx i => hG.linear ha hU tensor_linear l i hx, fun n l x hx i A => ?_,
    fun n l v hv x hx => Metric.tendsto_nhds.mpr fun ε hε => ?_,
    fun n l A hA x hx => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · refine hG.congr ha (fun b j p σ => ?_) hx
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      exact tensor_transpose hU b A p σ
    · simp only [Function.update_of_ne hj]
  · have hp := hG.pair ha hν hS h hB (Joint.Compact.replaces_current hν hS h hJ hB)
      (Joint.Compact.boundedPrediction_free hν) hU (tameLabels hν hS h hL hu) l [] {x}
      isCompact_singleton (by rintro _ rfl; exact hx) ε hε
    exact hp.mono fun t ht => ht v hv x rfl
  · have hq := Joint.Compact.quad hG ha hν hS h hL hu n l A hA [] {x}
      isCompact_singleton (by rintro _ rfl; exact hx) ε hε
    exact hq.mono fun t ht => ht x rfl

end Limit

/-- Spins, the bond current and the calibrated tensor have one joint
limit. It extends the kernels P and Q, and both conserved fields split
into magnetic pairs in the presence of all other insertions. -/
theorem exists_split (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hJ : IsLatticeCurrent ν S z μ K Δ Cj P L) (hB : SpinPairMeasurement ν K Δ Cj Bj P)
    (hL : IsLatticeStressTensor ν S z μ K Δ Bt Q T D)
    (hu : HasConstantNormalization ν S z Δ Bt Q T D u) :
    ∃ G : Mixed, IsSplit Δ Bj Bt P Q G ∧
      HasLatticeCorrelations ν (Joint.observable z (localTensor Δ Bt z D u)) G := by
  have hU := isLocalTensor Δ Bt z D u hν
  have hT := Joint.Compact.tensorBound_localTensor hν hS h hL hu
  obtain ⟨φ, hφ, G, hG⟩ := Joint.Compact.exists_limit hν hS h hU hT integerMesh_vanishing
  have ha : Vanishing (integerMesh ∘ φ) := integerMesh_vanishing.comp hφ.tendsto_atTop
  have hr := hG.resolved ha hν hS h hJ hB hL hu
  have hl : HasLatticeCorrelations ν (Joint.observable z (localTensor Δ Bt z D u)) G :=
    Joint.Compact.hasLatticeCorrelations_of_unique hν hS h hU hT fun b hb H hH n l x hx =>
      (hH.resolved hb hν hS h hJ hB hL hu).eq hr l hx
  refine ⟨G, ?_, hl⟩
  exact {
    smooth := fun n l => hG.smooth l
    permutation := hr.permutation
    spinLinear := hr.spinLinear
    currentLinear := hr.currentLinear
    tensorLinear := hr.tensorLinear
    tensorReduced := fun n l x hx i =>
      ⟨fun A => hr.transpose n l x hx i A, Mirror.tensor_one hU hl l hx i⟩
    currents := fun n l x hx => Mirror.currents_eq hJ.separated hl l hx
    tensors := fun n l x hx =>
      Mirror.stress_eq (hasLatticeCorrelations hL.continuum.conformal hu.limits) hl l hx
    pair := fun n l I A hA hi ε hε => hG.pair ha hν hS h hB
      (Joint.Compact.replaces_current hν hS h hJ hB) (Joint.Compact.boundedPrediction_free hν) hU
      (Limit.tameLabels hν hS h hL hu) l I A hA hi ε hε
    quad := Joint.Compact.quad hG ha hν hS h hL hu }

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
