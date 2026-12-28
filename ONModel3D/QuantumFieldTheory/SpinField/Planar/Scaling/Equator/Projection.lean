module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Strip

/-!
# From real one-leg projection to the time-direction Ward identity

The same ambient field, algebra and one-leg realization are used at
every order and for every component word. The projection inequality
only measures the first real component, possibly in a smaller region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Filter
open ConformalFieldTheory.Ward (PreservesFlow UnitDiamond RealTime)
open scoped Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {D D₀ U : Set (Point 2)}
    {W : JointDistribution 2 (Fin 2)} {Δ : ℝ} {n : ℕ}
    (A : Sector J D H) (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M D) (he : Exchange J M D) (hw : J.Represents W)
    (ho : IsOpen D) (hu : U ∈ 𝓝 (0 : Point 2)) (huD : U ⊆ D) (ha : A.Continues Δ U)

include A hM hM' hp he hw ho hu huD ha

/-- First identify the modular motion, then differentiate the ordered
vacuum products. This step uses no spacetime dilation law. -/
theorem unitDiamond_of_reduces
    (hr : Reduces A.embed.toContinuousLinearMap A.space (standard hM hM'))
    (l : Fin n → Fin 2) : UnitDiamond Δ (W n l) := by
  apply PreservesFlow.unitDiamond
  exact ⟨_, inter_mem hu (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1/4)),
    A.preserves hM hM' hp he hw hr (Set.inter_subset_left.trans huD) (ha.evolves ho huD) l⟩

variable (hD : D₀ ⊆ D) (hd : Dense (Submodule.span ℂ (windows A.vector D₀) : Set H))
    {P : Set E} (hP : closure P = (localSpace M J.vacuum.val : Set E))
    (h : NoGain J D D₀ P)

include hD hd hP h

/-- A single comparison with a dense family of real trials suffices. -/
theorem unitDiamond (l : Fin n → Fin 2) : UnitDiamond Δ (W n l) :=
  A.unitDiamond_of_reduces hM hM' hp he hw ho hu huD ha
    (A.reduces hM hM' hp hD hd hP h) l

/-- The two-scale cancellation gives the special conformal generator on
arbitrary compact real windows of the same ordered distribution. -/
theorem realTime {B : MomentFamily 2} {K : Kernel 2} (hb : IsJointWickPair B W)
    (hk : RepresentsSeparated B K) (hs : FirstZero.Ball.Similar K Δ) (l : Fin n → Fin 2) :
    RealTime Δ (W n l) :=
  ((A.unitDiamond hM hM' hp he hw ho hu huD ha hD hd hP h l).localRealTime hb hk hs).global
    hb hk hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector
end
