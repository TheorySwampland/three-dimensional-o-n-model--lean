module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Entry

/-! One marked copy cancels one factorial. Enlarging the residual
sum drops the constraint that the removed copy is also admissible. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open StatisticalMechanics.PhaseDiagram.XY.Current (Arrow)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (g : Graph I E) (B S : I → Prop) (c : Fin 2) (x a : I) (k : ℕ) (n : Config E)

omit [Fintype I] in
theorem degree_sum :
    (d g (n c) a : ℝ≥0∞) = ∑ u : Arrow E with g.tail u = a, (n c u.1 : ℝ≥0∞) := by
  rw [d,Nat.cast_sum,Finset.sum_filter,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ => by
    simp [Graph.tail,add_comm]

theorem arrow_sum (F : I → ℝ≥0∞) :
    (∑ j, ENNReal.ofReal (g.jump a j) * F j) =
      ∑ u : Arrow E with g.tail u = a, ENNReal.ofReal (g.coupling u.1 / 2) * F (g.head u) := by
  have he (j : I) : ENNReal.ofReal (g.jump a j) =
      ∑ u : Arrow E, if g.tail u = a ∧ g.head u = j then
        ENNReal.ofReal (g.coupling u.1 / 2) else 0 := by
    rw [Graph.jump,ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun u _ => by split <;> simp [StatisticalMechanics.PhaseDiagram.XY.Current.rate]
    exact fun u _ => ite_nonneg (div_nonneg (g.nonneg _) zero_le_two) le_rfl
  simp only [he,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by
    by_cases h : g.tail u = a <;> simp [h,ite_mul]

theorem arrow_item (u : Arrow E) (p : I → ℝ) :
    (bump c u.1 n c u.1 : ℝ≥0∞) * share g B S c x (g.tail u) (k+1) (bump c u.1 n) p ≤
      ENNReal.ofReal (g.coupling u.1 / 2) * item g B S c x (g.head u) k n p := by
  unfold share
  split
  · rename_i h
    have hm : count n < k := by
      have ht := h.1
      rw [count_bump] at ht
      omega
    rw [release_bump,item,ite_eq_left ⟨hm,Free.move u h.2⟩,
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,
      ← mul_assoc,ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  rw [mul_zero]
  exact zero_le

theorem arrow_le (u : Arrow E) (p : I → ℝ) :
    (∑' n, (n c u.1 : ℝ≥0∞) * share g B S c x (g.tail u) (k+1) n p) ≤
      ENNReal.ofReal (g.coupling u.1 / 2) * active g B S c x (g.head u) k p := by
  let f (n : Config E) := (n c u.1 : ℝ≥0∞) * share g B S c x (g.tail u) (k+1) n p
  have hs : Function.support f ⊆ Set.range (bump c u.1) := by
    intro n hn
    have hp : 0 < n c u.1 := Nat.pos_of_ne_zero fun h => hn (by simp [f,h])
    obtain ⟨m,he⟩ := bump_exists c u.1 n hp
    exact ⟨m,he.symm⟩
  rw [← (bump_injective c u.1).tsum_eq hs,active,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun n => arrow_item g B S c x k n u p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
