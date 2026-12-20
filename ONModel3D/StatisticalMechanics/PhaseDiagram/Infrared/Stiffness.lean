module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Flow
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! The energy of a local rotation is the sum of squared forward differences.
Every bond outside the incident set has both endpoint values zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

theorem stiffness_nonneg (a : Site →₀ ℝ) : 0 ≤ stiffness a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem stiffness_eq_tsum (a : Site →₀ ℝ) :
    stiffness a = ∑ i : Fin 3, ∑' x : Site, (a (x + Pi.single i 1) - a x)^2 := by
  let u (x : Site) (i : Fin 3) := (a (x + Pi.single i 1) - a x)^2
  have he (e : LatticeBond) : Function.uncurry u e = difference a e ^ 2 :=
    sub_sq_comm (a (target e)) (a e.1)
  have hz : ∀ e ∉ incidentBonds a.support, Function.uncurry u e = 0 := by
    intro e h
    rw [mem_incident, not_or] at h
    rw [he, difference, Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp h.2]
    simp
  have hs : Summable (Function.uncurry u) := summable_of_ne_finset_zero hz
  calc
    _ = ∑' e, Function.uncurry u e := by
      rw [tsum_eq_sum hz]
      exact Finset.sum_congr rfl fun e _ => (he e).symm
    _ = ∑' x, ∑' i, u x i := hs.tsum_prod
    _ = ∑' i, ∑' x, u x i := hs.tsum_comm.symm
    _ = _ := tsum_fintype _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
