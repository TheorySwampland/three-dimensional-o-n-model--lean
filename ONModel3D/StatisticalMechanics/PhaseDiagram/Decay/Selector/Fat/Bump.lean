module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Soup
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Center

/-! The windows of the cells of a tube are one outside a set of small volume, also after the
cells next to a few given ones are left out, decay-vanish.md, section five. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory
open Mass (Space slab sides)
open Tube (gap)
open scoped Classical ENNReal

variable {g : ℕ} {x : Cell} {y : Space} {s : ℝ}

theorem trapezoid_nonneg (g : ℕ) (s : ℝ) : 0 ≤ trapezoid g s := le_max_left _ _

theorem trapezoid_le_one (g : ℕ) (s : ℝ) : trapezoid g s ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem trapezoid_mem (h : trapezoid g s ≠ 0) : 0 < s ∧ s < 1 := by
  have h2 : (0 : ℝ) < 2 ^ (g + 3) := by positivity
  constructor
  · by_contra hn
    refine h (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans ?_)))
    nlinarith [not_lt.mp hn]
  · by_contra hn
    refine h (max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans ?_)))
    nlinarith [not_lt.mp hn]

theorem trapezoid_one (h : 2 / 2 ^ (g + 3) ≤ s) (h' : s ≤ 1 - 2 / 2 ^ (g + 3)) : trapezoid g s = 1 := by
  have h2 : (0 : ℝ) < 2 ^ (g + 3) := by positivity
  have h3 : 2 ≤ 2 ^ (g + 3) * s := by rwa [div_le_iff₀' h2] at h
  have h4 : 2 ≤ 2 ^ (g + 3) * (1 - s) := by
    have : 2 / 2 ^ (g + 3) ≤ 1 - s := by linarith
    rwa [div_le_iff₀' h2] at this
  rw [trapezoid, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem bump_nonneg (g : ℕ) (x : Cell) (y : Space) : 0 ≤ bump g x y :=
  prod_nonneg fun _ _ => trapezoid_nonneg _ _

theorem bump_le_one (g : ℕ) (x : Cell) (y : Space) : bump g x y ≤ 1 :=
  prod_le_one₀ (fun _ _ => trapezoid_nonneg _ _) fun _ _ => trapezoid_le_one _ _

theorem continuous_bump (g : ℕ) (x : Cell) : Continuous (bump g x) := by
  unfold bump trapezoid
  fun_prop

/-- The closed cell. -/
def room (g : ℕ) (x : Cell) : Set Space := slab (fun k => side g * x k) fun _ => side g

theorem measurableSet_room (g : ℕ) (x : Cell) : MeasurableSet (room g x) :=
  Mass.measurableSet_slab _ _

theorem scale_mul (g : ℕ) (a : ℝ) : side g * (2 ^ g * a) = a := by
  rw [side, ← mul_assoc, ← mul_pow]
  norm_num

theorem bump_mem (h : bump g x y ≠ 0) (k : Fin 3) : (x k : ℝ) < 2 ^ g * y k ∧ 2 ^ g * y k < x k + 1 := by
  have h1 := trapezoid_mem (prod_ne_zero_iff.mp h k (mem_univ k))
  constructor <;> linarith [h1.1, h1.2]

theorem bump_room (h : bump g x y ≠ 0) : y ∈ room g x := fun k => by
  obtain ⟨h1, h2⟩ := bump_mem h k
  have hs := side_pos g
  have h3 := scale_mul g (y k)
  constructor
  · rw [← h3]; exact mul_le_mul_of_nonneg_left h1.le hs.le
  · have := mul_le_mul_of_nonneg_left h2.le hs.le
    rw [h3] at this
    linarith

theorem bump_unique {x' : Cell} (h : bump g x y ≠ 0) (h' : bump g x' y ≠ 0) : x = x' := by
  funext k
  have h1 := bump_mem h k
  have h2 := bump_mem h' k
  have h3 : (x k : ℝ) < x' k + 1 := by linarith [h1.1, h2.2]
  have h4 : (x' k : ℝ) < x k + 1 := by linarith [h2.1, h1.2]
  have h5 : x k < x' k + 1 := by exact_mod_cast h3
  have h6 : x' k < x k + 1 := by exact_mod_cast h4
  omega

/-- The windows of different cells do not overlap. -/
theorem sum_bump_le (T : Finset Cell) (y : Space) : ∑ x ∈ T, bump g x y ≤ 1 := by
  by_cases h : ∃ x ∈ T, bump g x y ≠ 0
  · obtain ⟨x, hx, h⟩ := h
    rw [sum_eq_single_of_mem x hx fun x' _ hne => by
      by_contra h'
      exact hne (bump_unique h' h)]
    exact bump_le_one g x y
  · push Not at h
    rw [sum_eq_zero h]
    exact zero_le_one

/-- The part of a cell near its walls. -/
def wall (g : ℕ) (x : Cell) : Set Space := ⋃ k : Fin 3,
  slab (fun j => side g * x j) (Function.update (fun _ => side g) k (side g * (2 / 2 ^ (g + 3)))) ∪
  slab (Function.update (fun j => side g * x j) k (side g * (x k + 1 - 2 / 2 ^ (g + 3))))
    (Function.update (fun _ => side g) k (side g * (2 / 2 ^ (g + 3))))

theorem bump_one (h : y ∈ room g x) (h' : y ∉ wall g x) : bump g x y = 1 := by
  have hs := side_pos g
  refine prod_eq_one fun k _ => ?_
  have h3 := scale_mul g (y k)
  have hk (j : Fin 3) : side g * x j ≤ y j ∧ y j ≤ side g * x j + side g := h j
  have h1 : side g * x k + side g * (2 / 2 ^ (g + 3)) ≤ y k := by
    by_contra hn
    refine h' (Set.mem_iUnion.mpr ⟨k, .inl fun j => ?_⟩)
    by_cases hj : j = k
    · subst hj; rw [Function.update_self]; exact ⟨(hk j).1, (not_le.mp hn).le⟩
    · rw [Function.update_of_ne hj]; exact hk j
  have h2 : y k ≤ side g * (x k + 1 - 2 / 2 ^ (g + 3)) := by
    by_contra hn
    refine h' (Set.mem_iUnion.mpr ⟨k, .inr fun j => ?_⟩)
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self, Function.update_self]
      exact ⟨(not_le.mp hn).le, (hk j).2.trans_eq (by ring)⟩
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hk j
  refine trapezoid_one ?_ ?_
  · rw [← mul_add, ← h3] at h1
    have := le_of_mul_le_mul_left h1 hs
    linarith
  · rw [← h3] at h2
    have := le_of_mul_le_mul_left h2 hs
    linarith

theorem volume_room (g : ℕ) (x : Cell) : volume (room g x) = ENNReal.ofReal (side g ^ 3) := by
  rw [room, Mass.volume_slab _ _ fun _ => (side_pos g).le]
  congr 1
  ring

theorem volume_wall (g : ℕ) (x : Cell) :
    volume (wall g x) ≤ ENNReal.ofReal (6 * (side g ^ 3 * (2 / 2 ^ (g + 3)))) := by
  have hs := side_pos g
  set t : ℝ := 2 / 2 ^ (g + 3) with ht
  have ht0 : 0 < t := by positivity
  have h1 (c : Fin 3 → ℝ) (k : Fin 3) : volume (slab c (Function.update (fun _ => side g) k
      (side g * t))) = ENNReal.ofReal (side g ^ 3 * t) := by
    rw [Mass.volume_slab _ _ fun j => by
      by_cases hj : j = k
      · subst hj; rw [Function.update_self]; positivity
      · rw [Function.update_of_ne hj]; exact hs.le]
    congr 1
    fin_cases k <;> simp <;> ring
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (sum_le_sum fun k _ => (measure_union_le _ _).trans_eq (by rw [h1, h1])).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity)
    (by positivity), Nat.cast_ofNat, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
