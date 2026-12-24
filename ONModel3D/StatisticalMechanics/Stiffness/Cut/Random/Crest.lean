module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Pick
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The random surface: the distance to the faces of the box plus random bumps of
all dyadic scales. The displacement is small if no parameter is large, and the
local slope is bounded by an integer that reads only the nearby parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset

variable {J M r d κ : ℕ} {x y y' : Site}

/-- The parameters: a scale and a site of its sublattice. -/
abbrev Label (J M : ℕ) : Type := Fin (J + 1) × ↥(box (2 * M))

variable {ξ : Label J M → ℝ}

/-- The width of a parameter. -/
def width (a : Label J M) : ℝ := 2 ^ (a.1 : ℕ)

/-- The sum of the bumps. -/
def relief (ξ : Label J M → ℝ) (x : Site) : ℝ := ∑ a, cap a.1 a.2 x * ξ a

/-- The displaced distance to the faces. -/
def crest (ξ : Label J M → ℝ) (x : Site) : ℝ := rim M x + relief ξ x

/-- The size of a parameter that adds a small amount to the slope. -/
def tame (a : Label J M) : ℝ := 9608 * ((a.1 : ℕ) + 1) * 2 ^ (a.1 : ℕ)

/-- The parameters whose bumps may be seen in the cube of radius `r` around `x`. -/
def seen (J M : ℕ) (x : Site) (r : ℕ) : Finset (Label J M) :=
  univ.filter fun a => a.2.val ∈ cell (fun k => x k / mesh a.1) (r + 1)

/-- An integer bound of the slope in the cube of radius `r` around `x`. -/
def steep (ξ : Label J M → ℝ) (x : Site) (r : ℕ) : ℕ :=
  max 1 ((seen J M x r).sup fun a => ⌈|ξ a| / tame a⌉₊)

theorem width_pos (a : Label J M) : 0 < width a := by unfold width; positivity

theorem tame_pos (a : Label J M) : 0 < tame a := by unfold tame; positivity

theorem one_le_steep (ξ : Label J M → ℝ) (x : Site) (r : ℕ) : 1 ≤ steep ξ x r := le_max_left _ _

theorem abs_le_steep {a : Label J M} (h : a ∈ seen J M x r) :
    |ξ a| ≤ steep ξ x r * tame a := by
  rw [← div_le_iff₀ (tame_pos a)]
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Finset.le_sup
    (f := fun a => ⌈|ξ a| / tame a⌉₊) h).trans (le_max_right _ _)))

theorem sum_label (f : ℕ → Site → ℝ) (g : Label J M → ℝ) :
    ∑ a : Label J M, f a.1 a.2 * g a = ∑ i : Fin (J + 1), ∑ u : ↥(box (2 * M)), f i u * g (i, u) :=
  Fintype.sum_prod_type _

/-- The displacement of the faces. -/
theorem abs_relief_le {T : ℝ} (h : ∀ a, |ξ a| ≤ width a * T) (hT : 0 ≤ T) (x : Site) :
    |relief ξ x| ≤ 2 ^ (J + 1) * T := by
  rw [relief, sum_label (fun i u => cap i u x)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun i : Fin (J + 1) => (2:ℝ) ^ (i : ℕ) * T) fun i _ => ?_).trans ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun u : ↥(box (2 * M)) => cap i u x * (2 ^ (i : ℕ) * T)) fun u _ => ?_).trans ?_)
    · rw [abs_mul, abs_of_nonneg (cap_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (h (i, u)) (cap_nonneg _ _ _)
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) (sum_cap_le Subtype.val_injective i x)
  · rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (2:ℝ) ^ i)]
    refine mul_le_mul_of_nonneg_right ?_ hT
    have := geom_sum_eq (by norm_num : (2:ℝ) ≠ 1) (J + 1)
    rw [this]
    norm_num

theorem sum_slope (n : ℕ) : ∑ i ∈ range n, ((i:ℝ) + 1) / 2 ^ i = 4 - (2 * n + 4) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

theorem abs_relief_sub_le (hy : y ∈ cell x r) (hy' : y' ∈ cell x r) (hd : y' ∈ cell y d) :
    |relief ξ y - relief ξ y'| ≤ steep ξ x r * d := by
  have hk : (0:ℝ) ≤ steep ξ x r := Nat.cast_nonneg _
  have h0 : relief ξ y - relief ξ y' = ∑ i : Fin (J + 1), ∑ u : ↥(box (2 * M)),
      (cap i u y - cap i u y') * ξ (i, u) := by
    rw [relief, relief, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    exact sum_label (fun i u => cap i u y - cap i u y') ξ
  rw [h0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun i : Fin (J + 1) => steep ξ x r * d / 4 * ((((i : ℕ) : ℝ) + 1) / 2 ^ (i : ℕ)))
      fun i _ => ?_).trans ?_)
  · refine (abs_sum_cap_sub_le Subtype.val_injective (ξ := fun u => ξ (i, u))
      (T := steep ξ x r * (9608 * ((i : ℕ) + 1) * 2 ^ (i : ℕ))) (by positivity)
        fun u hu => ?_).trans ?_
    · refine abs_le_steep (a := (i, u)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      exact (Finset.mem_union.mp hu).elim (fun h => active_subset hy i h)
        fun h => active_subset hy' i h
    · have h1 : dist y y' ≤ d := dist_le_iff.mpr hd
      have h2 : ((mesh i : ℕ) : ℝ) = 76864 * (2 ^ (i : ℕ) * 2 ^ (i : ℕ)) := by
        unfold mesh
        rw [← mul_pow]
        norm_num
      rw [div_le_iff₀ (mesh_pos_real i), h2]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      field_simp
      ring
  · rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) / 2 ^ i), sum_slope]
    have h3 : (0:ℝ) ≤ (2 * ((J + 1 : ℕ) : ℝ) + 4) / 2 ^ (J + 1) := by positivity
    have h4 : 0 ≤ steep ξ x r * (d:ℝ) := by positivity
    have := mul_nonneg h4 h3
    linarith only [this]

/-- The slope of the surface. -/
theorem abs_crest_sub_le (hy : y ∈ cell x r) (hy' : y' ∈ cell x r) (hd : y' ∈ cell y d) :
    |crest ξ y - crest ξ y'| ≤ 2 * steep ξ x r * d := by
  have h1 := abs_relief_sub_le (ξ := ξ) hy hy' hd
  have h2 := rim_le_of_mem_cell (M := M) hd
  have h3 := rim_le_of_mem_cell (M := M) (mem_cell_comm.mp hd)
  have h4 : |(rim M y : ℝ) - rim M y'| ≤ d := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast abs_le.mpr ⟨by omega, by omega⟩
  have h5 : (1:ℝ) ≤ steep ξ x r := by exact_mod_cast one_le_steep ξ x r
  have h6 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) d)
  have h7 : crest ξ y - crest ξ y' = (rim M y - rim M y') + (relief ξ y - relief ξ y') := by
    unfold crest
    ring
  rw [h7]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h4, h6]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
