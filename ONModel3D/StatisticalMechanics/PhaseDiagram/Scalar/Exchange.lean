module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Switch

/-! Switch colors using only an open-edge path, without conditioning
on the mass of the source event. A cycle is the special case with no
source at either end. See scalar-phase/finite.md, lines 35–52. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

variable {β : ℝ} {S : Finset LatticeBond} {e : LatticeBond} {U : Set Net}

theorem exchange (hb : 0 < β) (x y : Site) (he : e ∉ S) (hu : Local S U)
    (h : ∀ ω ∈ U, ∀ w : Double,
      (∀ a b, (graph (support ω ∩ ↑S)).Reachable a b → agreement w a = agreement w b) →
      pairSource e.1 (target e) w = pairSource x y w) :
    (law hb).real (U ∩ pin e (1,0)) = (joint hb x y).real (U ∩ pin e (0,1)) := by
  classical
  rw [hu.pin_mass,hu.pin_mass]
  refine Finset.sum_congr rfl fun H hH => ?_
  obtain ⟨hs,ω,hω,rfl⟩ := Finset.mem_filter.mp hH
  have hh := Finset.mem_powerset.mp hs
  rw [law,mass_trace_pin hb _ _ he hh,mass_trace_pin hb _ _ he hh]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [source_self,one_mul,entry_exchange,mul_assoc]
  by_cases ha : background β S (traceEdges S ω) w = 0
  · rw [ha,mul_zero,mul_zero,mul_zero]
  have hw := h ω hω w fun _ _ hr => agreement_path hh ha (by rwa [trace_eq])
  rw [hw]

theorem cycle (hb : 0 < β) (e : LatticeBond) (n : ℕ) :
    (law hb).real (see e e.1 (target e) n ∩ pin e (1,0)) =
      (law hb).real (see e e.1 (target e) n ∩ pin e (0,1)) := by
  refine exchange hb 0 0 (Finset.notMem_erase _ _) (local_see e _ _ n) ?_
  intro ω hω w hw
  rw [source_self 0,source_eq,hw _ _ hω,agreement_sq]

theorem bypass (hb : 0 < β) (e : LatticeBond) :
    (law hb).real ({ω | (broken e ω).Reachable e.1 (target e)} ∩ pin e (1,0)) =
      (law hb).real ({ω | (broken e ω).Reachable e.1 (target e)} ∩ pin e (0,1)) := by
  have ht (a : Flag) : Monotone (fun n => see e e.1 (target e) n ∩ pin e a) :=
    fun _ _ h => Set.inter_subset_inter (see_mono e _ _ h) (Set.Subset.refl _)
  rw [measureReal_eq_measureReal_iff,← iUnion_see, Set.iUnion_inter,Set.iUnion_inter,
    (ht (1,0)).measure_iUnion,(ht (0,1)).measure_iUnion]
  exact iSup_congr fun n => (measureReal_eq_measureReal_iff).mp (cycle hb e n)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
