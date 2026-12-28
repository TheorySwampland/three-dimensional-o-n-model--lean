module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Color.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reeh.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Propagation

/-!
# One-source comparison for a joint orthogonal field

Any open source patch in the diamond suffices. A second open patch
of pulses in the commutant supplies separating vacuum vectors.
The internal symmetry used in the proof is a consequence of the
Euclidean law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom
open Inversion UniqueCFT.Modular Filter
open ConformalFieldTheory.Ward (PreservesFlow RealTime UnitDiamond)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {W : JointDistribution 2 (Fin 2)}
    {μ : FieldLaw 2} {B : MomentFamily 2} {Δ c : ℝ} {n : ℕ}
    {D₀ V : Set (Point 2)} {a b : Point 2}
    (hm : Reconstructs μ B W) (ho : OrthogonalLaw μ) (hr : J.IsRegular)
    (had : ∀ i, J.adjoint i = i) (hw : J.Represents W)
    (hp : Pulses J M region) (hp' : Pulses J M.commutant V) (hv : V ∈ 𝓝 b)
    (ht : TwoPoint J Δ c) (hΔ : 0 ≤ Δ)
    (hd : D₀ ∈ 𝓝 a) (hsub : D₀ ⊆ region)
    (hP : (localSpace M J.vacuum.val : Set E) ⊆
      closure (Submodule.span ℝ (trials J region) : Set E))
    (h : NoGain J region D₀ (Submodule.span ℝ (trials J region) : Set E))

include hm ho hr had hw hp hp' hv ht hΔ hd hsub hP h

theorem unitDiamond_of_patch (l : Fin n → Fin 2) : UnitDiamond Δ (W n l) := by
  have hM := Reeh.cyclic hr had hw hm.2.2.2.1 hp Shift.region_nhds
  have hM' := Reeh.cyclic hr had hw hm.2.2.2.1 hp' hv
  obtain ⟨S⟩ := single_sector hp hM'
  have hcyc := Reeh.subcyclic hr had hw hm.2.2.2.1 hd hsub S
  have he := (S.of_twoPoint ht hΔ).1.evolves Shift.region_open Set.inter_subset_left
  apply PreservesFlow.unitDiamond
  refine ⟨_, inter_mem Shift.core_nhds (Metric.closedBall_mem_nhds _ (by norm_num :
    (0 : ℝ) < 1/4)), S.preserves_color hM hM' hp hsub hcyc hP h hw ?_
      (Set.inter_subset_left.trans Set.inter_subset_left) he l⟩
  intro i
  obtain ⟨R, h₀, hi, hs⟩ := Color.action ho hm hr had hw i region
  exact ⟨R, h₀, hi, fun {_} hy => hs _ hy⟩

theorem realTime_of_patch (l : Fin n → Fin 2) : RealTime Δ (W n l) :=
  Propagation.realTime hm.2.2.2.1 hm.2.2.1
    (unitDiamond_of_patch hm ho hr had hw hp hp' hv ht hΔ hd hsub hP h l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
