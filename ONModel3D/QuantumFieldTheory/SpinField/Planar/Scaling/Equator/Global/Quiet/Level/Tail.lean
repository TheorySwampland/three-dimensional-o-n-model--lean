module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform tail from costs at the scale of the source. The refinement
from one dyadic mesh to the next is compared with the correlation length
of the source. A summable bound in the ratio of the two lengths, and the
vanishing of the cost at every fixed ratio, suffice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter Finset
open scoped Topology

variable {V : ℝ → ℕ → ℝ} {s : ℝ → ℤ} {g : ℤ → ℝ} {j₀ : ℕ}

private theorem path (v : ℕ → ℝ) {j i : ℕ} (h : j ≤ i) :
    |v j - v i| ≤ ∑ l ∈ Ico j i, |v l - v (l+1)| := by
  simpa only [Real.dist_eq] using dist_le_Ico_sum_dist v h

/-- The mesh index minus the source index is the ratio of the lengths. -/
theorem tail_of_dominated (hg : Summable g)
    (hb : ∀ᶠ T in atTop, ∀ j ≥ j₀, |V T (2^j) - V T (2^(j+1))| ≤ g (j - s T))
    (h0 : ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ j ≥ j₀, (j:ℤ) - s T = k →
      |V T (2^j) - V T (2^(j+1))| ≤ ε) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ T in atTop, ∀ᶠ i : ℕ in atTop, |V T (2^j) - V T (2^i)| ≤ ε := by
  classical
  obtain ⟨A,hA⟩ := summable_iff_vanishing_norm.mp hg (ε/2) (half_pos hε)
  let δ := ε / (2 * (A.card + 1))
  have hδ : 0 < δ := by positivity
  have hsmall := (eventually_all_finset A).mpr fun k _ => h0 k δ hδ
  filter_upwards [eventually_ge_atTop j₀] with j hj
  filter_upwards [hb,hsmall] with T hT hk
  filter_upwards [eventually_ge_atTop j] with i hi
  let c := fun l : ℕ => |V T (2^l) - V T (2^(l+1))|
  let k := fun l : ℕ => (l:ℤ) - s T
  have hinj : Function.Injective k := fun a b h => by
    dsimp only [k] at h
    omega
  have hge {l : ℕ} (hl : l ∈ Ico j i) : j₀ ≤ l := hj.trans (mem_Ico.mp hl).1
  refine (path (fun l => V T (2^l)) hi).trans ?_
  rw [← sum_filter_add_sum_filter_not (Ico j i) (fun l => k l ∈ A)]
  have h₁ : ∑ l ∈ Ico j i with k l ∈ A, c l ≤ A.card * δ := by
    refine (sum_le_card_nsmul _ _ δ fun l hl => ?_).trans ?_
    · obtain ⟨hl,ha⟩ := mem_filter.mp hl
      exact hk (k l) ha l (hge hl) rfl
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hδ.le
    exact card_le_card_of_injOn k (fun l hl => (mem_filter.mp hl).2) hinj.injOn
  have h₂ : ∑ l ∈ Ico j i with k l ∉ A, c l ≤ ε/2 := by
    let B := ((Ico j i).filter fun l => k l ∉ A).image k
    have hd : Disjoint B A := disjoint_left.mpr fun x hx => by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hl).2
    have hn := (hA B hd).le
    rw [sum_image hinj.injOn] at hn
    exact (sum_le_sum fun l hl => hT l (hge (mem_filter.mp hl).1)).trans
      ((le_abs_self _).trans hn)
  have h₃ : (A.card:ℝ) * δ ≤ ε/2 := by
    have hp : (0:ℝ) < A.card + 1 := by positivity
    rw [show ε/2 = (A.card+1) * δ by dsimp only [δ]; field_simp]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
