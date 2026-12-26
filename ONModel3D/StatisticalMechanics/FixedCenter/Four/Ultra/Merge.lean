module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Orientation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra.Split
import Mathlib.Tactic

/-! In two copies with fixed combined counts, reverse the arrows in the
second copy. The resulting divergence is the difference of the two fluxes.
Every labelled orientation has the same weight. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra

open Finset PhaseDiagram.XY
variable {A V : Type} [Fintype A] [DecidableEq V]

def flux (e : A → V × V) (m : A → ℕ) : V → ℤ :=
  ∑ a, m a • jump (e a)

theorem flux_add (e : A → V × V) (m n : A → ℕ) :
    flux e (m + n) = flux e m + flux e n := by
  simp only [flux, Pi.add_apply, add_smul, sum_add_distrib]

theorem flux_zero (e : A → V × V) : flux e 0 = 0 := by simp [flux]

variable [DecidableEq A]

theorem flux_single (e : A → V × V) (a : A) (k : ℕ) :
    flux e (Pi.single a k) = k • jump (e a) := by
  rw [flux, sum_eq_single_of_mem a (mem_univ _), Pi.single_eq_same]
  intro b _ h
  rw [Pi.single_eq_of_ne h, zero_smul]

theorem table_induction {P : (A → ℕ) → Prop} (hz : P 0)
    (hs : ∀ m a, P m → P (m + Pi.single a 1)) (m : A → ℕ) : P m := by
  suffices ∀ k : ℕ, ∀ n : A → ℕ, ∑ a, n a = k → P n from this _ m rfl
  intro k
  induction k with
  | zero =>
    intro n hn
    have he : n = 0 := funext fun a => Nat.eq_zero_of_le_zero
      ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq hn)
    exact he.symm ▸ hz
  | succ k ih =>
    intro n hn
    obtain ⟨a, ha⟩ : ∃ a, n a ≠ 0 := by
      by_contra! h
      simp [h] at hn
    let w := n - Pi.single a 1
    have he : w + Pi.single a 1 = n := funext fun i => Nat.sub_add_cancel (single_le ha i)
    rw [← he] at hn ⊢
    apply hs
    apply ih
    simp only [Pi.add_apply, sum_add_distrib, Pi.single_apply, sum_ite_eq', mem_univ,
      ↓reduceIte] at hn
    exact Nat.succ.inj hn

variable [Fintype V]

def readDiff (e : A → V × V) (z : V → ℤ) (p : Tables A) : ℝ :=
  if flux e p.1 - flux e p.2 = z then 1 else 0

def merged (e : A → V × V) (r : A → ℝ) (m : A → ℕ) (z : V → ℤ) : ℝ :=
  ∑ p ∈ splits m, Current.weight r p.1 * Current.weight r p.2 * readDiff e z p

theorem merged_step (e : A → V × V) (r : A → ℝ) (m : A → ℕ) (a : A) (z : V → ℤ) :
    ((m + Pi.single a 1 : A → ℕ) a : ℝ) * merged e r (m + Pi.single a 1) z =
      r a * (merged e r m (z + jump (e a)) + merged e r m (z - jump (e a))) := by
  have hf (p : Tables A) : readDiff e (z + jump (e a)) p =
      readDiff e z (p.1, p.2 + Pi.single a 1) := by
    simp only [readDiff, flux_add, flux_single, one_smul, ← sub_sub, sub_eq_iff_eq_add]
  have hg (p : Tables A) : readDiff e (z - jump (e a)) p =
      readDiff e z (p.1 + Pi.single a 1, p.2) := by
    simp only [readDiff, flux_add, flux_single, one_smul]
    rw [add_sub_right_comm]
    simp only [eq_sub_iff_add_eq]
  unfold merged
  simp_rw [hf, hg]
  rw [mul_add, ← lower_right, ← lower_left, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← add_mul, ← mem_splits.mp hp, Pi.add_apply, Nat.cast_add, add_comm (p.2 a : ℝ)]

theorem merged_eq (e : A → V × V) (r : A → ℝ) (m : A → ℕ) :
    ∃ l, ∀ z, merged e r m z = Current.weight r m * walk l z := by
  induction m using table_induction with
  | hz =>
    refine ⟨[], fun z => ?_⟩
    simp [merged, splits_zero, readDiff, flux_zero, Current.weight_zero, walk, eq_comm (a := z)]
  | hs m a ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨e a :: l, fun z => ?_⟩
    have hw := Current.lower_weight r m (Pi.single a 1)
    rw [Current.falling_single, Current.ratePower_single] at hw
    have hp : 0 < ((m + Pi.single a 1 : A → ℕ) a : ℝ) := by
      rw [Pi.add_apply, Pi.single_eq_same]
      positivity
    apply mul_left_cancel₀ hp.ne'
    rw [merged_step, hl, hl, ← mul_assoc _ (Current.weight _ _), hw, walk]
    ring

theorem merged_le (e : A → V × V) {r : A → ℝ} (hr : ∀ a, 0 ≤ r a) (m : A → ℕ)
    {x y : V} (hxy : x ≠ y) (n : ℕ) :
    merged e r m ((n + 2) • jump (x, y)) ≤ merged e r m (n • jump (x, y)) := by
  obtain ⟨l, hl⟩ := merged_eq e r m
  rw [hl, hl]
  exact mul_le_mul_of_nonneg_left (orientation_le hxy _ _) (Current.weight_nonneg hr _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ultra
