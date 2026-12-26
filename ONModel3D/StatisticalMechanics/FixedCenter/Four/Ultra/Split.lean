module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Inversion
import Mathlib.Tactic

/-! Split a given multiplicity table between two copies. Distinguishing an
arrow in one copy cancels its factorial by the usual lowering identity. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open Finset
open PhaseDiagram.XY
open PhaseDiagram.XY.Current (lower_weight ratePower_single falling_single)
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Tables (A : Type) := (A → ℕ) × (A → ℕ)

def splits (m : A → ℕ) : Finset (Tables A) :=
  let S := Fintype.piFinset fun a => Iic (m a)
  (S ×ˢ S).filter fun p => p.1 + p.2 = m

theorem mem_splits {m : A → ℕ} {p : Tables A} : p ∈ splits m ↔ p.1 + p.2 = m := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  subst m
  simp only [splits, mem_filter, mem_product, Fintype.mem_piFinset, mem_Iic, Pi.add_apply]
  exact ⟨⟨fun _ => Nat.le_add_right _ _, fun _ => Nat.le_add_left _ _⟩, trivial⟩

theorem splits_zero : splits (0 : A → ℕ) = {(0, 0)} := by
  ext p
  rw [mem_splits, mem_singleton]
  refine ⟨fun h => Prod.ext (funext fun i => ?_) (funext fun i => ?_), ?_⟩
  · exact (Nat.add_eq_zero_iff.mp (congrFun h i)).1
  · exact (Nat.add_eq_zero_iff.mp (congrFun h i)).2
  · rintro rfl
    exact zero_add _

theorem splits_swap (m : A → ℕ) (f : Tables A → ℝ) :
    ∑ p ∈ splits m, f p = ∑ p ∈ splits m, f p.swap := by
  apply sum_nbij' Prod.swap Prod.swap
  · intro p hp
    rw [mem_splits, Prod.fst_swap, Prod.snd_swap, add_comm]
    exact mem_splits.mp hp
  · intro p hp
    rw [mem_splits, Prod.fst_swap, Prod.snd_swap, add_comm]
    exact mem_splits.mp hp
  all_goals intros; rfl

omit [Fintype A] in
theorem single_le {a : A} {n : A → ℕ} (h : n a ≠ 0) : Pi.single a 1 ≤ n := by
  intro i
  by_cases he : i = a
  · subst i
    rw [Pi.single_eq_same]
    exact Nat.one_le_iff_ne_zero.mpr h
  rw [Pi.single_eq_of_ne he]
  exact Nat.zero_le _

theorem lower_left (a : A) (m : A → ℕ) (r : A → ℝ) (f : Tables A → ℝ) :
    (∑ p ∈ splits (m + Pi.single a 1), (p.1 a : ℝ) * (Current.weight r p.1 * Current.weight r p.2 * f p)) =
      r a * ∑ p ∈ splits m, Current.weight r p.1 * Current.weight r p.2 * f (p.1 + Pi.single a 1, p.2) := by
  let d := (Pi.single a 1 : A → ℕ)
  rw [← sum_filter_of_ne (p := fun p : Tables A => d ≤ p.1)
    (fun p _ hp => single_le fun he => hp (by rw [he, Nat.cast_zero, zero_mul])), mul_sum]
  symm
  apply sum_nbij' (fun p => (p.1 + d, p.2)) (fun p => (p.1 - d, p.2))
  · rintro ⟨n, k⟩ hp
    rw [mem_filter, mem_splits]
    exact ⟨(add_right_comm n d k).trans (congrArg (· + d) (mem_splits.mp hp)),
      fun i => Nat.le_add_left _ _⟩
  · rintro ⟨n, k⟩ hp
    obtain ⟨he, hd⟩ := mem_filter.mp hp
    rw [mem_splits] at he ⊢
    apply add_right_cancel (b := d)
    change (n - d) + k + d = m + d
    rw [add_right_comm, show n - d + d = n from funext fun i => Nat.sub_add_cancel (hd i)]
    exact he
  · intro p hp
    exact Prod.ext (funext fun i => Nat.add_sub_cancel (p.1 i) (d i)) rfl
  · intro p hp
    exact Prod.ext (funext fun i => Nat.sub_add_cancel ((mem_filter.mp hp).2 i)) rfl
  · rintro ⟨n, k⟩ hp
    have hl := lower_weight r n d
    rw [show d = Pi.single a 1 from rfl, falling_single, ratePower_single] at hl
    change r a * (Current.weight r n * Current.weight r k * f (n + d, k)) =
      ((n + d) a : ℝ) * (Current.weight r (n + d) * Current.weight r k * f (n + d, k))
    rw [← mul_assoc ((n + d) a : ℝ), ← mul_assoc ((n + d) a : ℝ), hl]
    ring

theorem lower_right (a : A) (m : A → ℕ) (r : A → ℝ) (f : Tables A → ℝ) :
    (∑ p ∈ splits (m + Pi.single a 1), (p.2 a : ℝ) * (Current.weight r p.1 * Current.weight r p.2 * f p)) =
      r a * ∑ p ∈ splits m, Current.weight r p.1 * Current.weight r p.2 * f (p.1, p.2 + Pi.single a 1) := by
  rw [splits_swap (m + _), splits_swap m]
  simpa only [Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk,
    mul_comm (Current.weight r _) (Current.weight r _)] using lower_left a m r (fun p => f p.swap)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
