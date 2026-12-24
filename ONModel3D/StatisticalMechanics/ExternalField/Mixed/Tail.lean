module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Power
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The exponential of the graph distance is summable over the lattice.
Its sum over sites far from a given one is small, uniformly in the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang

theorem length_triangle (x y : Site) : length (x + y) ≤ length x + length y := by
  unfold length
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

theorem summable_line {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-(c * |(n : ℝ)|)) := by
  have h : Summable fun n : ℕ => Real.exp (-(c * (n : ℝ))) := by
    simpa only [mul_neg, mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h

theorem summable_length {c : ℝ} (hc : 0 < c) :
    Summable fun x : Site => Real.exp (-(c * length x)) := by
  classical
  let g (n : ℤ) := Real.exp (-(c * |(n : ℝ)|))
  have hg : Summable g := summable_line hc
  have hf (x : Site) : Real.exp (-(c * length x)) = ∏ i, g (x i) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rfl
  refine summable_of_sum_le (c := ∏ _i : Fin 3, ∑' n, g n) (fun _ => (Real.exp_pos _).le) fun s => ?_
  let t (i : Fin 3) := s.image fun x => x i
  have hs : s ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
  calc ∑ x ∈ s, Real.exp (-(c * length x)) ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, g (x i) := by
        simp only [hf]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
          Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    _ = ∏ i, ∑ n ∈ t i, g n := (Finset.prod_univ_sum t fun _ n => g n).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => (Real.exp_pos _).le)
        fun i _ => hg.sum_le_tsum _ fun n _ => (Real.exp_pos _).le

theorem exists_tail {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) : ∃ m : ℝ, ∀ (x : Site) (T : Finset Site),
    (∀ y ∈ T, m ≤ length (y - x)) → ∑ y ∈ T, Real.exp (-(c * length (y - x))) ≤ ε := by
  classical
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (summable_length hc) ε hε
  refine ⟨(∑ z ∈ s, length z) + 1, fun x T hT => ?_⟩
  let U := T.map (Equiv.subRight x).toEmbedding
  have hd : Disjoint U s := by
    rw [Finset.disjoint_left]
    intro z hz hzs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    have h1 := Finset.single_le_sum (fun z _ => length_nonneg z) hzs
    have h2 := hT y hy
    change length (y - x) ≤ _ at h1
    linarith only [h1, h2]
  have h := (le_abs_self _).trans (hs U hd).le
  rw [Finset.sum_map] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
