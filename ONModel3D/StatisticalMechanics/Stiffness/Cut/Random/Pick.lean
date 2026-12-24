module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Cap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The bump at the nearest site of the sublattice is bounded below on the whole
cube around a given site. The number of sites with the same nearest site and the
number of bumps seen in a cube are bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset

variable {j m r : ℕ} {x y : Site}

/-- The nearest site of the sublattice. -/
def pick (j : ℕ) (x : Site) : Site := fun k => (x k + 38432 * 4 ^ j) / mesh j

theorem mesh_eq (j : ℕ) : (mesh j : ℤ) = 2 * (38432 * 4 ^ j) := by
  unfold mesh
  push_cast
  ring

theorem abs_sub_pick_le (j : ℕ) (x : Site) (k : Fin 3) :
    |x k - mesh j * pick j x k| ≤ 38432 * 4 ^ j := by
  have hD := mesh_pos_int j
  have e1 := Int.emod_add_mul_ediv (x k + 38432 * 4 ^ j) (mesh j)
  have e2 := Int.emod_nonneg (x k + 38432 * 4 ^ j) hD.ne'
  have e3 := Int.emod_lt_of_pos (x k + 38432 * 4 ^ j) hD
  have e4 := mesh_eq j
  rw [abs_le]
  unfold pick
  constructor <;> linarith only [e1, e2, e3, e4]

/-- One bump is large on the whole cube. -/
theorem le_cap_pick (h : y ∈ cell x (2 * 2 ^ j)) : 1 / 32 ≤ cap j (pick j x) y := by
  have hD := mesh_pos_real j
  have h1 : dist x ((mesh j : ℤ) • pick j x) ≤ mesh j / 2 := by
    refine (dist_pi_le_iff (by positivity)).mpr fun k => ?_
    rw [Int.dist_eq, Pi.smul_apply, smul_eq_mul, ← Int.cast_sub, ← Int.cast_abs]
    have h2 : (|x k - mesh j * pick j x k| : ℤ) ≤ ((38432 * 4 ^ j : ℤ) : ℝ) :=
      Int.cast_le.mpr (abs_sub_pick_le j x k)
    refine h2.trans (le_of_eq ?_)
    unfold mesh
    push_cast
    ring
  have h2 : dist x y ≤ mesh j / 4 := by
    refine (dist_le_iff.mpr h).trans ?_
    have h3 : (2:ℝ) ^ j ≤ 4 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h4 : (0:ℝ) ≤ 4 ^ j := by positivity
    unfold mesh
    push_cast
    linarith only [h3, h4]
  have h3 : dist y ((mesh j : ℤ) • pick j x) / mesh j ≤ 3 / 4 := by
    rw [div_le_iff₀ hD]
    have := dist_triangle_left y ((mesh j : ℤ) • pick j x) x
    linarith only [this, h1, h2]
  have h4 : 1 / 4 ≤ max 0 (1 - dist y ((mesh j : ℤ) • pick j x) / mesh j) :=
    le_max_of_le_right (by linarith only [h3])
  rw [cap]
  linarith only [h4]

theorem pick_mem_box (j : ℕ) (h : x ∈ box m) : pick j x ∈ box m := by
  refine mem_box.mpr fun k => ?_
  have h1 := mem_box.mp h k
  have h2 := abs_sub_pick_le j x k
  have h3 := mesh_eq j
  have h4 : (1:ℤ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
  have h5 := abs_sub_abs_le_abs_sub ((mesh j : ℤ) * pick j x k) (x k)
  rw [abs_sub_comm, abs_mul, abs_of_pos (mesh_pos_int j)] at h5
  by_contra hc
  have h6 : (m:ℤ) + 1 ≤ |pick j x k| := by omega
  have h7 := mul_le_mul_of_nonneg_left h6 (mesh_pos_int j).le
  have hm : (0:ℤ) ≤ m := Int.natCast_nonneg m
  have h8 := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ mesh j by omega) hm
  linarith only [h1, h2, h3, h4, h5, h7, h8]

theorem card_cell (x : Site) (r : ℕ) : (cell x r).card = (2 * r + 1) ^ 3 := by
  rw [cell, Pi.card_Icc]
  have h (k : Fin 3) : (Finset.Icc (x k - (r:ℤ)) (x k + r)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The sites with the same nearest site of the sublattice. -/
theorem card_pick_le (A : Finset Site) (j : ℕ) (u : Site) :
    (A.filter fun x => pick j x = u).card ≤ (2 * mesh j) ^ 3 := by
  refine (Finset.card_le_card (t := cell ((mesh j : ℤ) • u) (38432 * 4 ^ j)) fun x hx => ?_).trans ?_
  · obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hx
    refine mem_cell.mpr fun k => ?_
    push_cast
    exact abs_sub_pick_le j x k
  · rw [card_cell]
    refine Nat.pow_le_pow_left ?_ 3
    have := Nat.one_le_pow j 4 (by norm_num)
    unfold mesh
    omega

/-- The bumps which do not vanish somewhere in a cube. -/
theorem active_subset (h : y ∈ cell x r) (i : ℕ) :
    active i y ⊆ cell (fun k => x k / mesh i) (r + 1) := by
  intro u hu
  refine mem_cell.mpr fun k => ?_
  have h1 := Fintype.mem_piFinset.mp hu k
  rw [Finset.mem_insert, Finset.mem_singleton] at h1
  have h2 := abs_le.mp (mem_cell.mp h k)
  have hD := mesh_pos_int i
  have hle {a b : ℤ} (hab : a - b ≤ r) : a / mesh i ≤ b / mesh i + r := by
    rw [← Int.add_mul_ediv_right _ _ hD.ne']
    refine Int.ediv_le_ediv hD ?_
    have := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ mesh i by omega) (Int.natCast_nonneg r)
    linarith only [hab, this]
  have h3 := hle h2.2
  have h4 := hle (a := x k) (b := y k) (by omega)
  rw [abs_le]
  push_cast
  constructor <;> rcases h1 with h1 | h1 <;> omega

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
