module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.SourceLift

/-! Remove the positive time regulator in the source pairing. The
spectral Abel limit is taken for the precise reversed-left word. The
Euclidean pairing is continuous without restriction on either arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced

open OSReconstruction Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor clusterTensor_apply)
open scoped Topology

variable {N : ℕ+} {M : MomentFamily N} {D : Reduced N} {n m : ℕ}

abbrev Source (n : ℕ) := Section43CompactOrderedSource 2 n

def Matches (φ : Test 2 n) (f : Source n) : Prop :=
  section43FrequencyProjection 2 n φ = section43FourierLaplaceTransformComponentMap 2 n f

theorem Matches.representative {φ : Test 2 n} {f : Source n} (h : Matches φ f) :
    section43FourierLaplaceRepresentative 2 n ⟨f.f,f.ordered⟩
      (section43FrequencyRepresentative 2 n φ) := by
  obtain ⟨F,hF,hq⟩ := section43FourierLaplaceTransformComponent_has_representative
    2 n f.f f.ordered f.compact
  exact section43FrequencyRepresentative_is_fourierLaplaceRepresentative_of_quotient_eq
    2 n φ _ F hF (Eq.trans h hq.symm)

theorem matches_dense (n : ℕ) : Dense {φ : Test 2 n | ∃ f, Matches φ f} := by
  refine (dense_section43FourierLaplace_compact_ordered_frequency_preimage 2 n).mono ?_
  rintro φ ⟨f,hf⟩
  exact ⟨f,hf.symm⟩

theorem tendsto_os_shift (f : SchwartzNPoint 2 n) (g : SchwartzNPoint 2 m) :
    Tendsto (fun t : ℝ => f.osConjTensorProduct (timeShiftSchwartzNPoint t g))
      (𝓝[>] 0) (𝓝 (f.osConjTensorProduct g)) := by
  have ht : Continuous (timeShiftVec 2) := by
    apply continuous_pi
    intro j
    by_cases hj : j = 0
    · simp only [timeShiftVec,ite_eq_left hj]
      exact continuous_id
    · simp only [timeShiftVec,ite_eq_right hj]
      exact continuous_const
  have he : (fun t : ℝ => f.osConjTensorProduct (timeShiftSchwartzNPoint t g)) =
      (fun t => clusterTensor f.osConj g (timeShiftVec 2 t)) := by
    funext t
    ext x
    rw [clusterTensor_apply,SchwartzNPoint.osConjTensorProduct,SchwartzMap.tensorProduct_apply,
      timeShiftSchwartzNPoint_apply]
    rfl
  have hc : Continuous (fun t : ℝ => f.osConjTensorProduct (timeShiftSchwartzNPoint t g)) := by
    rw [he]
    exact (continuous_clusterTensor _ _).comp ht
  have hz : timeShiftSchwartzNPoint 0 g = g := by ext; simp
  exact (hc.tendsto' 0 _ (by rw [hz])).mono_left nhdsWithin_le_nhds

theorem full_frequency (D : Reduced N) (k : ℕ) (l : Fin (k+1) → Fin N) (f : Test 2 (k+1)) :
    (D k l).toSpectralData.fullFrequencyDistribution
      (physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) f)) =
      D.full (k+1) l f := by
  have he : OSReconstruction.flattenSchwartzNPoint (d := 2) f =
      _root_.flattenSchwartzNPoint (d := 2) f := by ext; rfl
  rw [he,(D k l).toSpectralData.fullFrequencyDistribution_physicsFourier,
    (D k l).toSpectralData_reducedBoundaryDistribution]
  rfl

theorem OrderedRecovery.source_right (he : D.OrderedRecovery M) (hos : IsOSMultiplet M)
    (l : Fin n → Fin N) (b : Fin (m+1) → Fin N)
    {φ : Test 2 n} {ψ : Test 2 (m+1)} {f : Source n} {g : Source (m+1)}
    (hφ : Matches φ f) (hψ : Matches ψ g) :
    D.full (n+(m+1)) (Fin.append (l ∘ Fin.rev) b) (φ.conjTensorProduct ψ) =
      M (n+(m+1)) (Fin.append l b) (f.f.osConjTensorProduct g.f) := by
  let c := Fin.append (l ∘ Fin.rev) b
  let T := (D (n+m) c).toSpectralData.fullFrequencyDistribution
  have hT : HasFourierSupportIn (section43WightmanSpectralRegion 2 (n+(m+1))) T :=
    (D (n+m) c).toSpectralData.fullFrequencyDistribution_support
  have hbase : T (section43OS24FlatBaseKernel_succRight 2 n m φ ψ) =
      D.full (n+(m+1)) c (φ.conjTensorProduct ψ) := by
    refine (hasFourierSupportIn_eqOn hT (fun p hp =>
      (physicsFourierFlatCLM_flatten_conjTensorProduct_eq_OS24FlatBaseKernel_on_spectralRegion_succRight
        2 n m φ ψ hp).symm)).trans ?_
    exact D.full_frequency (n+m) c _
  have hlim := tendsto_Tflat_section43OS24Kernel_succRight_to_flatBase 2 n m φ ψ T hT
  have hv := ((M (n+(m+1)) (Fin.append l b)).continuous.tendsto _).comp
    (tendsto_os_shift f.f g.f)
  refine hbase.symm.trans (tendsto_nhds_unique (hlim.congr' ?_) hv)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht]
  exact he.regulated hos l b φ ψ ⟨f.f,f.ordered⟩ ⟨g.f,g.ordered⟩ f.compact g.compact
    hφ.representative hψ.representative t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Reduced
end
