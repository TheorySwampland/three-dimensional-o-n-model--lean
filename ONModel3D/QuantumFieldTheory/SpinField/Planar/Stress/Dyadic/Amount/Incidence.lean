module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Count

/-!
# Counting old roots seen by a marked cell

The old-root cells indexed by different displacements are disjoint.
Thus one may pay the cardinality of a single clipped table for the
entire sum over all displacements.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) {M : ℝ}

def incidence (ω : Sample) (b : Bool) (u : Site) : ℝ :=
  ∑ k ∈ (N.labels ω 0).filter (fun j => j.1 = b),
    ∑ i ∈ N.labels ω (-u), if i ∈ N.cut ω k then (1 : ℝ) else 0

theorem incidence_nonneg (ω : Sample) (b : Bool) (u : Site) : 0 ≤ N.incidence ω b u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg zero_le_one le_rfl

private theorem count_seen (ω : Sample) (k : Label) (s : Finset Site) :
    (∑ u ∈ s, ∑ i ∈ N.labels ω (-u), if i ∈ N.cut ω k then (1 : ℝ) else 0) ≤
      (N.cut ω k).card := by
  have hd : Set.PairwiseDisjoint (s : Set Site) (fun u => N.labels ω (-u)) := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact huv (neg_injective (((N.mem_labels _ _ _).mp hi).symm.trans
      ((N.mem_labels _ _ _).mp hj)))
  rw [← Finset.sum_biUnion hd, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (Finset.card_le_card fun _ hi => (Finset.mem_filter.mp hi).2)

theorem incidence_sum (hc : N.Comparable) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (b : Bool) (s : Finset Site) :
    (∑ u ∈ s, N.incidence ω b u) ≤ capacity N.k * M ^ 3 := by
  have hm := (N.depth_one false).trans (hM false)
  have hp := capacity_pos N.k
  unfold incidence
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (capacity N.k * M ^ 3) ?_) ?_
  · intro k _
    exact (N.count_seen ω k s).trans ((N.card_cut hc ω k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (N.depth_one k.1))
        (hM k.1) 3) hp.le))
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast N.marks_card ω 0 b)

theorem incidence_le (hc : N.Comparable) (hM : ∀ b, N.depth b ≤ M)
    (ω : Sample) (b : Bool) (u : Site) :
    N.incidence ω b u ≤ capacity N.k * M ^ 3 := by
  simpa only [Finset.sum_singleton] using N.incidence_sum hc hM ω b {u}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
