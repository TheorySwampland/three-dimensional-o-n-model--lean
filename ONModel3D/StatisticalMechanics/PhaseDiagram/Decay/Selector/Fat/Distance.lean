module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Cell

/-! The inverse distances of the cells and their sums in the thin tubes,
non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Tube (gap share)

/-- The inverse distance of two cells. -/
def near (g : ℕ) (x y : Cell) : ℝ := (side g * gap x y)⁻¹

theorem near_nonneg (g : ℕ) (x y : Cell) : 0 ≤ near g x y :=
  inv_nonneg.mpr (mul_nonneg (side_pos g).le (Nat.cast_nonneg _))

theorem near_comm (g : ℕ) (x y : Cell) : near g x y = near g y x := by rw [near, near, Tube.gap_comm]

theorem natAbs_le_gap (x y : Cell) (k : Fin 3) : (y k - x k).natAbs ≤ gap x y := by
  rw [gap]
  fin_cases k
  exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)]

theorem gap_triangle (x y z : Cell) : gap x z ≤ gap x y + gap y z := by
  have h (k : Fin 3) : (z k - x k).natAbs ≤ gap x y + gap y z := by
    have h1 := natAbs_le_gap x y k
    have h2 := natAbs_le_gap y z k
    omega
  exact max_le (h 0) (max_le (h 1) (h 2))

theorem near_mul (g : ℕ) (x y y' : Cell) (h : x ≠ y) (h' : y ≠ y') (h'' : x ≠ y') :
    near g x y * near g y y' ≤ near g x y' * (near g x y + near g y y') := by
  have hp {a b : Cell} (h : a ≠ b) : 0 < side g * gap a b := mul_pos (side_pos g)
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => h (Tube.gap_eq_zero.mp h0)))
  have h1 := hp h
  have h2 := hp h'
  have h3 := hp h''
  have h4 : side g * gap x y' ≤ side g * gap x y + side g * gap y y' := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (side_pos g).le
    exact_mod_cast gap_triangle x y y'
  rw [near, near, near]
  generalize side g * gap x y = p at h1 h4 ⊢
  generalize side g * gap y y' = q at h2 h4 ⊢
  generalize side g * gap x y' = r at h3 h4 ⊢
  have h5 : p⁻¹ * q⁻¹ * r ≤ p⁻¹ + q⁻¹ := by
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    field_simp
    ring
  calc p⁻¹ * q⁻¹ = r⁻¹ * (p⁻¹ * q⁻¹ * r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The sum of the inverse distances in one tube. -/
theorem near_sum {g q : ℕ} (hq : 2 * q ≤ g) (x y : Cell) :
    share (side g) (2 ^ (g - 2 * q)) q * ∑ y' ∈ tube g q x, near g y y' ≤ 300 := by
  have h1 := Tube.tube_le (isTube_tile hq x) y
  have hg := side_pos g
  have h2 : ∑ y' ∈ tube g q x, near g y y' = (side g)⁻¹ * ∑ y' ∈ tube g q x, ((gap y y' : ℕ) : ℝ)⁻¹ := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_inv _ _
  have h3 : share (side g) (2 ^ (g - 2 * q)) q * ((side g)⁻¹ * (300 * (q + 1) *
      ((2 ^ (g - 2 * q) : ℕ) : ℝ) ^ 2)) = 300 := by
    rw [share]
    push_cast
    field_simp
  rw [h2]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hg.le)) ?_).trans_eq h3
  rw [share]
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
