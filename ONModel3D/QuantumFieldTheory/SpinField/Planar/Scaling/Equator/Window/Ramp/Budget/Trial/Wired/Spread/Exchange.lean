module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread.Fold

/-! A common partner for the two local estimates gives a
pointwise bound by the sum of the two diagonal readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Thermal.Length.Arrival (four four_nonneg)
open Current.Twist.Row Current.Twist.Row.Label.Diagonal

variable {I E J R α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype J] [Fintype R] [DecidableEq J]

def factor (K : ℝ) : ℝ := 4 * K * fold K

theorem factor_pos {K : ℝ} (h : 1 ≤ K) : 0 < factor K :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h)) (fold_pos h)

variable {G : Graph I E} {A : Graph J R} {D B V F : Finset α} {P : α → I}
    {Q : α → J} {a : J} {K g b : ℝ} {i j : α}
    (h : Local G 1 D P B K g b) (t : Lift G A D P Q a K)

namespace Lift

include t

theorem exchange (hi : i ∈ D) (hj : j ∈ D) (u : α) (hu : u ∈ D) :
    four A a a (Q i) (Q j) 1 ≤
      K * (four A a a (Q i) (Q u) 1 + four A a a (Q j) (Q u) 1) := by
  apply le_of_mul_le_mul_right _ (t.positive u hu)
  refine (Jump.exchange A 1 a a (Q i) (Q j) (Q u)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (t.ratio j hj u hu) (four_nonneg ..))
    (mul_le_mul_of_nonneg_left (t.ratio i hi u hu) (four_nonneg ..))).trans_eq ?_
  ring

include h

theorem pointwise (hi : i ∈ D) (hj : j ∈ D) :
    b * four A a a (Q i) (Q j) 1 ≤
      factor K * g * (four A a a (Q i) (Q i) 1 + four A a a (Q j) (Q j) 1) := by
  classical
  obtain ⟨F,hf,hfc,hFi⟩ := t.restrict h hi
  obtain ⟨T,ht,htc,hTj⟩ := t.restrict h hj
  have hc : (D.card:ℝ) ≤ 4 * (F ∩ T).card := by
    have hu : ((F ∪ T).card:ℝ) ≤ D.card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.union_subset hf ht))
    have he := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_union_add_card_inter F T)
    rw [Nat.cast_add, Nat.cast_add] at he
    linarith only [hu,he,hfc,htc]
  have hf' : F ∩ T ⊆ F := Finset.inter_subset_left
  have ht' : F ∩ T ⊆ T := Finset.inter_subset_right
  have he := Finset.sum_le_sum (s := F ∩ T) fun u hu =>
    t.exchange hi hj u (hf (hf' hu))
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at he
  have hu := he.trans (mul_le_mul_of_nonneg_left (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg hf' fun _ _ _ => four_nonneg ..)
    (Finset.sum_le_sum_of_subset_of_nonneg ht' fun _ _ _ => four_nonneg ..)) h.pos.le)
  have hn := mul_le_mul_of_nonneg_right hc
    (mul_nonneg h.double.le (four_nonneg A a a (Q i) (Q j) 1))
  apply le_of_mul_le_mul_left _ h.card_pos
  unfold factor
  linarith only [hn,mul_le_mul_of_nonneg_left hu h.double.le,
    mul_le_mul_of_nonneg_left (add_le_add hFi hTj) h.pos.le]

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
end
