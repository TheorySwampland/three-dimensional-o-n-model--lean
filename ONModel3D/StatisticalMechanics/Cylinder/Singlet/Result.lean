module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Cluster
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Invariance
import Mathlib.Tactic

/-! The singlet conclusion of the oscillator spectrum follows from its vacuum and count fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

/-- The oscillator counts give ten singlet states in the first cluster,
including two at zero momentum. The lower window has rank one and its
entire space is the vacuum line. -/
theorem cluster {N : ℕ+} {β ρ : ℝ} {lead : ℕ+ → ℝ} (hN : 2 ≤ N.val)
    (vacuum : ∀ L : ℕ+, Even L.val → 4 ≤ L.val → IsVacuumValue N L β (lead L))
    (count : ∀ D : ℝ, 0 < D → ∀ u v : ℝ, u < v →
      u ∉ Set.range frequency → v ∉ Set.range frequency →
      Uniformly N D (fun L _ R c p => WindowCount β ρ (lead L) c L R p u v)) :
    FirstSingletCluster N β lead := by
  refine cluster_of_invariant hN ?_ (count 1 zero_lt_one)
  filter_upwards [eventually_ge_atTop (4 : ℕ+)] with L hL he
  have h := vacuum L he hL
  exact ⟨h.1, Vacuum.invariant h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
