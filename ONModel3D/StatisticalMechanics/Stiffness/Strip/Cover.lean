module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Double counting for sums over tiles and over balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Stiffness.Geometry (cube mem_cube)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {ι κ : Type*}

/-- A sum over a family of sets in which every element belongs to at most K sets. -/
theorem sum_cover_le (I : Finset ι) (J : ι → Finset κ) {U : Finset κ} (hU : ∀ i ∈ I, J i ⊆ U)
    {f : κ → ℝ} (hf : ∀ j, 0 ≤ f j) {K : ℝ}
    (hK : ∀ j, ∀ I₀ : Finset ι, (∀ i ∈ I₀, j ∈ J i) → (I₀.card : ℝ) ≤ K) :
    ∑ i ∈ I, ∑ j ∈ J i, f j ≤ K * ∑ j ∈ U, f j := by
  have h : ∑ i ∈ I, ∑ j ∈ J i, f j = ∑ j ∈ U, ∑ i ∈ I.filter (fun i => j ∈ J i), f j := by
    refine Finset.sum_comm' fun i j => ?_
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h, hU i h.1 h.2⟩, fun h => h.1⟩
  rw [h, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hK j _ fun i hi => (Finset.mem_filter.mp hi).2) (hf j)

/-- A site is within distance 2 R of at most 729 tiles of side R. -/
theorem tile_count (S : Finset Site) {R : ℕ} (hR : 1 ≤ R) (x : Site)
    (hJ : ∀ z ∈ S, ∀ j, |x j - R * z j| ≤ 2 * R) : (S.card : ℝ) ≤ 729 := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [h0]
    norm_num
  have hR2 : (0:ℤ) < R := by exact_mod_cast hR
  have h : S.card ≤ (box 4).card := by
    refine Finset.card_le_card_of_injOn (fun z => z - z₀) (fun z hz => ?_) fun z _ w _ h =>
      sub_left_injective h
    rw [Finset.mem_coe, Pressure.box_mem_iff]
    intro j
    have h1 := abs_le.mp (hJ z hz j)
    have h2 := abs_le.mp (hJ z₀ hz₀ j)
    change -((4:ℕ):ℤ) ≤ z j - z₀ j ∧ z j - z₀ j ≤ ((4:ℕ):ℤ)
    push_cast
    constructor
    · by_contra hn
      have h3 : z j - z₀ j + 5 ≤ 0 := by linarith [not_le.mp hn]
      nlinarith [h1.2, h2.1]
    · by_contra hn
      have h3 : 5 ≤ z j - z₀ j := by linarith [not_le.mp hn]
      nlinarith [h1.1, h2.2]
  rw [Pressure.box_card] at h
  exact_mod_cast h

/-- A site belongs to the balls of radius b around few sites. -/
theorem ball_count (I : Finset Site) (b : ℕ) (x : Site) (hI : ∀ y ∈ I, x ∈ move y (box b)) :
    (I.card : ℝ) ≤ (2 * b + 1) ^ 3 := by
  have h : I.card ≤ (move x (box b)).card := by
    refine Finset.card_le_card fun y hy => ?_
    have h1 := hI y hy
    rw [Scalar.mem_cell_iff] at h1 ⊢
    rwa [dist_comm]
  rw [show (move x (box b)).card = (box b).card from Finset.card_map _, Pressure.box_card] at h
  exact_mod_cast h

/-- The tile of a site. -/
def tileOf (R : ℕ) (x : Site) : Site := fun j => x j / (R:ℤ)

theorem mem_tileOf {R : ℕ} (hR : 1 ≤ R) (x : Site) : x ∈ cube ((R:ℤ) • tileOf R x) R := by
  have hR2 : (0:ℤ) < R := by exact_mod_cast hR
  rw [mem_cube]
  intro j
  have h1 := Int.emod_add_mul_ediv (x j) R
  have h2 := Int.emod_nonneg (x j) hR2.ne'
  have h3 := Int.emod_lt_of_pos (x j) hR2
  change (R:ℤ) * (x j / R) ≤ x j ∧ x j < (R:ℤ) * (x j / R) + R
  constructor <;> linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
