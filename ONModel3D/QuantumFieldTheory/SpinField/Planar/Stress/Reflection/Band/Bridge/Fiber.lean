module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Marginal

/-! Reindex a local event by the saved ambient bonds and the free central entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

open Classical
variable {r : Region}

def records (r : Region) : Finset (BondState (D r)) := Finset.univ.image saved

theorem saved_fixed {τ : BondState (D r)} (hτ : τ ∈ records r) : saved τ = τ := by
  obtain ⟨ω,_,rfl⟩ := Finset.mem_image.mp hτ
  funext i e
  by_cases he : seen r e.val.1 (target e.val) <;> simp [saved, he]

theorem record_sum (μ : ProbabilityMeasure (SpinConfiguration 2))
    (E : Finset (BondState (A r))) :
    (∑ ω ∈ E, weight μ ω) =
      ∑ τ ∈ records r, ∑ b ∈ trials r with localState τ b ∈ E, weight μ (combine τ b) := by
  have he : (∑ ω ∈ E, weight μ ω) =
      ∑ ω : BondState (D r) with restrict ω ∈ E, weight μ ω := by
    have h := marginal (sub r) μ (fun ω => ω ∈ E)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at h
    refine h.trans (Finset.sum_congr ?_ fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter]
    rfl
  rw [he]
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

theorem local_mem (τ : BondState (D r)) (b : Table r) (ρ : BondState (A r)) :
    localState τ b ∈ fiber r.s r.L ρ ↔ recState τ = ρ := by
  rw [fiber, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change recState (combine τ b) = ρ ↔ _
  rw [rec_combine]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
