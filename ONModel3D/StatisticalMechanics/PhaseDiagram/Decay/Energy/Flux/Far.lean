module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Field.GeomSum

/-! The transverse sums of a kernel with an inverse first power and an inverse
cube for its second differences, reconnect/prefix.md after (6) and before (7).
Evenness in the first coordinate turns a layer difference into second
differences, so the layer sums converge absolutely and the flux is bounded by
the constant of the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step)
open Radial (rad slice flux)

/-- The largest transverse coordinate. -/
def wide (y : ℤ × ℤ) : ℕ := max y.1.natAbs y.2.natAbs

theorem mem_ring {y : ℤ × ℤ} {n : ℕ} : y ∈ (Finset.box n : Finset (ℤ × ℤ)) ↔ wide y = n := Int.mem_box

/-- The inverse cube outside a square. -/
def tail (n : ℕ) (y : ℤ × ℤ) : ℝ := if n < wide y then 1 / (wide y : ℝ)^3 else 0

theorem tail_sum {n : ℕ} (hn : 0 < n) (S : Finset (ℤ × ℤ)) : ∑ y ∈ S, tail n y ≤ 8 / n := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h0 (y) : 0 ≤ tail n y := by unfold tail; split_ifs <;> positivity
  let M := S.sup wide
  have hsub : S ⊆ (Finset.range (M+1)).biUnion fun k => (Finset.box k : Finset (ℤ × ℤ)) := by
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨wide y,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := wide) hy)),mem_ring.mpr rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => h0 y).trans ?_
  rw [Finset.sum_biUnion fun k _ l _ hkl => Finset.disjoint_left.mpr fun y hk hl =>
    hkl ((mem_ring.mp hk).symm.trans (mem_ring.mp hl))]
  have hring (k : ℕ) : ∑ y ∈ (Finset.box k : Finset (ℤ × ℤ)), tail n y =
      if n < k then 8 / (k:ℝ)^2 else 0 := by
    have h1 : ∀ y ∈ (Finset.box k : Finset (ℤ × ℤ)), tail n y = if n < k then 1 / (k:ℝ)^3 else 0 :=
      fun y hy => by rw [tail,mem_ring.mp hy]
    rw [Finset.sum_congr rfl h1,Finset.sum_const]
    split_ifs with hk
    · have hk0 : k ≠ 0 := by omega
      rw [Int.card_box hk0,nsmul_eq_mul]
      push_cast
      field_simp
    · simp
  simp only [hring]
  have h2 (m : ℕ) : ∑ k ∈ Finset.range (m+1), (if n < k then 8 / (k:ℝ)^2 else 0) ≤
      if n < m then 8 / (n:ℝ) - 8 / m else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases h : n < m + 1
      · simp only [h,ite_true]
        have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have h3 : 8 / ((m+1 : ℕ):ℝ)^2 ≤ 8 / (m:ℝ) - 8 / ((m+1 : ℕ):ℝ) := by
          push_cast
          rw [div_sub_div _ _ hm0.ne' (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        rcases Nat.lt_or_ge n m with hl | hl
        · simp only [hl,ite_true] at ih
          linarith
        · obtain rfl : n = m := by omega
          simp only [lt_irrefl,ite_false] at ih
          linarith
      · have hl : ¬ n < m := by omega
        simp only [h,hl,ite_false] at ih ⊢
        linarith
  refine (h2 M).trans ?_
  split_ifs
  · have : 0 ≤ 8 / (M:ℝ) := by positivity
    linarith
  · positivity

theorem tail_summable {n : ℕ} (hn : 0 < n) : Summable (tail n) ∧ ∑' y, tail n y ≤ 8 / n := by
  have h0 (y) : 0 ≤ tail n y := by unfold tail; split_ifs <;> positivity
  have h1 := summable_of_sum_le h0 (tail_sum hn)
  exact ⟨h1,h1.tsum_le_of_sum_le (tail_sum hn)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
