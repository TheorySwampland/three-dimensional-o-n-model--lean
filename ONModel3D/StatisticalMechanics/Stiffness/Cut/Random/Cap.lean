module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Shape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bumps on a sublattice, continuity/scalar-variance/mass.md, section 3. The
bumps of one scale have total height at most one and a small Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset

variable {j : ℕ} {u x y : Site}

/-- The mesh of the bumps of width `2 ^ j`. -/
def mesh (j : ℕ) : ℕ := 76864 * 4 ^ j

/-- The bump of scale `j` at the site `u` of the sublattice. -/
def cap (j : ℕ) (u x : Site) : ℝ := max 0 (1 - dist x ((mesh j : ℤ) • u) / mesh j) / 8

/-- The bumps of scale `j` which do not vanish at `x` are among these. -/
def active (j : ℕ) (x : Site) : Finset Site :=
  Fintype.piFinset fun k => {x k / mesh j, x k / mesh j + 1}

theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity

theorem mesh_pos_int (j : ℕ) : (0:ℤ) < mesh j := by exact_mod_cast mesh_pos j

theorem mesh_pos_real (j : ℕ) : (0:ℝ) < mesh j := by exact_mod_cast mesh_pos j

theorem dist_le_iff {d : ℕ} : dist x y ≤ d ↔ y ∈ cell x d := by
  rw [dist_pi_le_iff (Nat.cast_nonneg d), mem_cell]
  refine forall_congr' fun k => ?_
  rw [Int.dist_eq, abs_sub_comm]
  exact_mod_cast Iff.rfl

theorem cap_nonneg (j : ℕ) (u x : Site) : 0 ≤ cap j u x :=
  div_nonneg (le_max_left _ _) (by norm_num)

theorem cap_le (j : ℕ) (u x : Site) : cap j u x ≤ 1 / 8 := by
  refine div_le_div_of_nonneg_right (max_le zero_le_one ?_) (by norm_num)
  have : 0 ≤ dist x ((mesh j : ℤ) • u) / mesh j := by positivity
  linarith only [this]

theorem cap_eq_zero (h : u ∉ active j x) : cap j u x = 0 := by
  have hD := mesh_pos_int j
  have hD' := mesh_pos_real j
  suffices (mesh j : ℝ) ≤ dist x ((mesh j : ℤ) • u) by
    rw [cap, max_eq_left, zero_div]
    rw [sub_nonpos, one_le_div hD']
    exact this
  by_contra hc
  rw [not_le] at hc
  refine h (Fintype.mem_piFinset.mpr fun k => ?_)
  have h1 := (dist_pi_lt_iff hD').mp hc k
  rw [Int.dist_eq] at h1
  have h2 : |x k - mesh j * u k| < mesh j := by
    rw [Pi.smul_apply, smul_eq_mul] at h1
    exact_mod_cast h1
  rw [abs_lt] at h2
  have e1 := Int.emod_add_mul_ediv (x k) (mesh j)
  have e2 := Int.emod_nonneg (x k) hD.ne'
  have e3 := Int.emod_lt_of_pos (x k) hD
  have l1 : x k / mesh j - 1 < u k := by
    refine lt_of_mul_lt_mul_left (a := (mesh j : ℤ)) ?_ hD.le
    rw [mul_sub, mul_one]
    linarith only [h2.2, e1, e2]
  have l2 : u k < x k / mesh j + 2 := by
    refine lt_of_mul_lt_mul_left (a := (mesh j : ℤ)) ?_ hD.le
    rw [mul_add]
    linarith only [h2.1, e1, e3]
  rw [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem card_active_le (j : ℕ) (x : Site) : (active j x).card ≤ 8 := by
  rw [active, Fintype.card_piFinset]
  refine (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun k _ => Finset.card_le_two).trans ?_
  simp

theorem abs_cap_sub_le (j : ℕ) (u x y : Site) :
    |cap j u x - cap j u y| ≤ dist x y / (8 * mesh j) := by
  have hD := mesh_pos_real j
  rw [cap, cap, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have h1 := abs_max_sub_max_le_abs (1 - dist x ((mesh j : ℤ) • u) / mesh j)
    (1 - dist y ((mesh j : ℤ) • u) / mesh j) 0
  rw [max_comm _ (0:ℝ), max_comm _ (0:ℝ)] at h1
  have h2 := abs_dist_sub_le x y ((mesh j : ℤ) • u)
  have h3 : |1 - dist x ((mesh j : ℤ) • u) / mesh j - (1 - dist y ((mesh j : ℤ) • u) / mesh j)| ≤
      dist x y / mesh j := by
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hD, abs_sub_comm]
    exact div_le_div_of_nonneg_right h2 hD.le
  refine (div_le_div_of_nonneg_right (h1.trans h3) (by norm_num)).trans_eq ?_
  rw [div_div, mul_comm]

section Sum

variable {κ : Type*} [Fintype κ] {v : κ → Site}

theorem card_filter_le (hv : Function.Injective v) (A : Finset Site) :
    (univ.filter fun k => v k ∈ A).card ≤ A.card :=
  Finset.card_le_card_of_injOn v (fun _ hk => (Finset.mem_filter.mp hk).2) hv.injOn

theorem sum_cap_le (hv : Function.Injective v) (j : ℕ) (x : Site) : ∑ k, cap j (v k) x ≤ 1 := by
  rw [← Finset.sum_filter_of_ne (p := fun k => v k ∈ active j x)
    fun k _ hk => by_contra fun hn => hk (cap_eq_zero hn)]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => cap_le j (v k) x).trans ?_
  have : ((univ.filter fun k => v k ∈ active j x).card : ℝ) ≤ 8 := by
    exact_mod_cast (card_filter_le hv _).trans (card_active_le j x)
  rw [nsmul_eq_mul]
  linarith only [this]

/-- The slope of a combination of the bumps of one scale. -/
theorem abs_sum_cap_sub_le (hv : Function.Injective v) {ξ : κ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ k, v k ∈ active j x ∪ active j y → |ξ k| ≤ T) :
    |∑ k, (cap j (v k) x - cap j (v k) y) * ξ k| ≤ 2 * T * dist x y / mesh j := by
  have hD := mesh_pos_real j
  rw [← Finset.sum_filter_of_ne (p := fun k => v k ∈ active j x ∪ active j y) fun k _ hk => by
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    exact hk (by rw [cap_eq_zero hn.1, cap_eq_zero hn.2, sub_zero, zero_mul])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (dist x y / (8 * mesh j) * T) fun k hk => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (abs_cap_sub_le j _ x y) (h k (Finset.mem_filter.mp hk).2) (abs_nonneg _)
      (by positivity)
  · have h1 : ((univ.filter fun k => v k ∈ active j x ∪ active j y).card : ℝ) ≤ 16 := by
      exact_mod_cast (card_filter_le hv _).trans ((Finset.card_union_le _ _).trans
        (add_le_add (card_active_le j x) (card_active_le j y)))
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp
    ring

end Sum

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
