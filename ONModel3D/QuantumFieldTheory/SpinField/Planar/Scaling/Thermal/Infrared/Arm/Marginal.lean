module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Rewire.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Fiber

/-! The joint free-bond table has the prescribed marginal on the observed
annulus. Reindex it by the exterior record and the free central entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open StatisticalMechanics MeasureTheory
open Stress.Fixed.Gap.Arm (BondState)
open Stress.Fixed.Gap.Arm.Band
open Collision (State)
open Rewire (probability probability_eq)
open Exclusion.Delete.Bond (local_restrict)
open Classical

variable {Ω : Finset Site} {β : ℝ}

theorem event (hβ : 0 ≤ β) (ν : State) (E : Finset (BondState Ω)) :
    (Exclusion.Delete.Bond.law (fun _ => β) ν).toMeasure.real
      (Exclusion.Delete.Bond.restrict Ω ⁻¹' (E : Set (BondState Ω))) =
      ∑ ω ∈ E, probability β ν ω := by
  let f := Exclusion.Delete.Bond.restrict Ω
  have he : f ⁻¹' (E : Set (BondState Ω)) = ⋃ ω ∈ E, f ⁻¹' {ω} := by
    ext w
    simp
  have hd : Set.PairwiseDisjoint ↑E (fun ω => f ⁻¹' {ω}) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun z hx hy => hxy
      ((show f z = x from hx).symm.trans (show f z = y from hy))
  rw [he, measureReal_biUnion_finset hd (fun w _ => (local_restrict {w}).measurable)]
  exact Finset.sum_congr rfl fun w _ => probability_eq hβ ν w

theorem total (hβ : 0 ≤ β) (ν : State) (Ω : Finset Site) :
    (∑ ω : BondState Ω, probability β ν ω) = 1 := by
  rw [← event hβ ν]
  simp

namespace Resample

open Stress.Fixed.Gap.Arm.Band.Bridge

variable {r : Region}

theorem marginal (hβ : 0 ≤ β) (ν : State) (E : Finset (BondState (A r))) :
    (∑ ω ∈ E, probability β ν ω) =
      ∑ ω : BondState (D r) with restrict ω ∈ E, probability β ν ω := by
  rw [← event hβ ν, ← event hβ ν]
  refine congrArg (Measure.real _) ?_
  ext ω
  simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem record_sum (hβ : 0 ≤ β) (ν : State) (E : Finset (BondState (A r))) :
    (∑ ω ∈ E, probability β ν ω) =
      ∑ τ ∈ records r, ∑ b ∈ trials r with localState τ b ∈ E, probability β ν (combine τ b) := by
  rw [marginal hβ ν E]
  have hm (ω : BondState (D r))
      (_ : ω ∈ Finset.univ.filter (fun ω => restrict ω ∈ E)) : saved ω ∈ records r :=
    Finset.mem_image.mpr ⟨ω,Finset.mem_univ _,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := saved) hm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  symm
  refine Finset.sum_bij (fun b _ => combine τ b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
       (saved_combine τ b).trans (saved_fixed hτ)⟩
  · intro b hb b' hb' e
    have hc : Central b := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have hc' : Central b' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb').1).2
    exact (free_combine τ b hc).symm.trans ((congrArg free e).trans (free_combine τ b' hc'))
  · intro ω hω
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hω
    have hc : combine τ (free ω) = ω := by
      rw [← h', combine_saved, combine_free]
    refine ⟨free ω, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, central_free ω⟩, ?_⟩, hc⟩
    rw [localState, hc]
    exact (Finset.mem_filter.mp h).2

end Resample
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
