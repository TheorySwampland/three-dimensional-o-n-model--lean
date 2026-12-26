module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Definition
import Mathlib.Tactic

/-! Isolate the interaction of a pendant in both the vector action
and the scalar sign action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {i k x : V}

/-- Remove all interactions at a given site. -/
def cut (J : V → V → ℝ) (i u v : V) : ℝ := if u = i ∨ v = i then 0 else J u v

theorem cut_symm (hJ : ∀ u v, J u v = J v u) (i u v : V) : cut J i u v = cut J i v u := by
  simp only [cut, or_comm, hJ u v]

theorem cut_nonneg (hJ0 : ∀ u v, 0 ≤ J u v) (i u v : V) : 0 ≤ cut J i u v := by
  unfold cut
  split_ifs
  exacts [le_rfl, hJ0 u v]

variable [Fintype V]

theorem cut_congr {A : Type} {y z : V → A} (he : ∀ j, j ≠ i → y j = z j) (f : A → A → ℝ) :
    (∑ u, ∑ v, cut J i u v * f (y u) (y v)) = ∑ u, ∑ v, cut J i u v * f (z u) (z v) := by
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold cut
  split_ifs with e
  · simp
  rw [he u (not_or.mp e).1, he v (not_or.mp e).2]

theorem split_cut (hJ : ∀ u v, J u v = J v u) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) {f : V → V → ℝ}
    (hf : ∀ u v, f u v = f v u) :
    (∑ u, ∑ v, J u v * f u v) / 2 =
      (∑ u, ∑ v, cut J i u v * f u v) / 2 + f i x := by
  have he (u v : V) : J u v * f u v = cut J i u v * f u v +
      (if u = i then if v = x then f i x else 0 else 0) +
      (if u = x then if v = i then f i x else 0 else 0) := by
    by_cases hu : u = i
    · subst u
      by_cases hv : v = x
      · simp [cut, hj, hv, hix]
      simp [cut, hj, hv, hix]
    by_cases hv : v = i
    · subst v
      rw [hJ, hf]
      by_cases hx : u = x
      · simp [cut, hj, hx, hix.symm]
      simp [cut, hj, hu, hx]
    simp [cut, hu, hv]
  simp only [he, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel]
  ring

theorem energy_congr {y z : V → ℝ} (he : ∀ j, j ≠ i → y j = z j) :
    Wick.energy (cut J i) y = Wick.energy (cut J i) z :=
  congrArg (· / 2) (cut_congr he (· * ·))

theorem energy_split (hJ : ∀ u v, J u v = J v u) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (r : V → ℝ) :
    Wick.energy J r = Wick.energy (cut J i) r + r i * r x :=
  split_cut hJ hix hj (f := fun u v => r u * r v) fun _ _ => mul_comm _ _

theorem action_split (hJ : ∀ u v, J u v = J v u) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (h y : V → SpinSpace N) :
    action J h y =
      (∑ u, ∑ v, cut J i u v * ⟪y u, y v⟫_ℝ) / 2 +
        (∑ u ∈ Finset.univ.erase i, ⟪h u, y u⟫_ℝ) + ⟪y i, y x⟫_ℝ + ⟪h i, y i⟫_ℝ := by
  rw [action, split_cut hJ hix hj (f := fun u v => ⟪y u, y v⟫_ℝ)
      (fun _ _ => real_inner_comm _ _),
    ← Finset.sum_erase_add Finset.univ (fun u => ⟪h u, y u⟫_ℝ) (Finset.mem_univ i)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
