module

public import ONModel3D.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Basic
import Mathlib.Tactic.Linarith

/-! Nested lattice cells of `growth/stop.md`. Division of integer coordinates
is Euclidean, so negative sites and points on a common face use the same
half-open convention. Centers are in real space, including at side one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height

open Wave (Space)

/-- Embed an unscaled lattice site. -/
def point (x : Site) : Space := WithLp.toLp 2 fun i => (x i : ℝ)

/-- Index of the half-open cell of side `2^n` containing x. -/
def tile (n : ℕ) (x : Site) : Site := fun i => x i / (2 : ℤ) ^ n

/-- The center indexed by the cell label, not by a preferred endpoint. -/
def midpoint (n : ℕ) (d : Site) : Space :=
  WithLp.toLp 2 fun i => ((d i : ℝ) + 1 / 2) * (2 : ℝ) ^ n

def center (n : ℕ) (x : Site) : Space := midpoint n (tile n x)

/-- The closed max-norm box centered at c. -/
def Inside (c : Space) (r : ℝ) (x : Space) : Prop := ∀ i, |x i - c i| ≤ r

/-- The stopping box at a fixed multiple of the cell size. -/
def enlarged (K : ℝ) (n : ℕ) (b z : Site) : Prop :=
  Inside (center n b) (K * (2 : ℝ) ^ n) (point z)

variable {x y b z : Site} {m n : ℕ} {K L r s : ℝ} {p q u : Space}

theorem Inside.mono (h : Inside p r q) (hrs : r ≤ s) : Inside p s q :=
  fun i => (h i).trans hrs

theorem Inside.symm (h : Inside p r q) : Inside q r p := fun i => by
  rw [abs_sub_comm]
  exact h i

theorem Inside.trans (h : Inside p r q) (g : Inside q s u) : Inside p (r + s) u := by
  intro i
  rw [abs_sub_comm]
  exact (abs_sub_le _ (q i) _).trans (add_le_add (h.symm i) (g.symm i))

theorem Inside.norm_sub (h : Inside p r q) : ‖q - p‖ ≤ 2 * r :=
  Wave.norm_le_of_coord ((abs_nonneg _).trans (h 0)) h

theorem tile_iff {d : Site} :
    tile n x = d ↔ ∀ i, d i * (2 : ℤ) ^ n ≤ x i ∧ x i < d i * 2 ^ n + 2 ^ n := by
  simp only [tile, funext_iff, Int.ediv_eq_iff_of_pos (show (0 : ℤ) < 2 ^ n by positivity)]

theorem tile_parent (hmn : m ≤ n) (x : Site) :
    tile (n - m) (tile m x) = tile n x := by
  funext i
  simp only [tile, Int.ediv_ediv_of_nonneg (show (0 : ℤ) ≤ 2 ^ m by positivity),
    ← pow_add, Nat.add_sub_of_le hmn]

theorem tile_mono (hmn : m ≤ n) (h : tile m x = tile m y) : tile n x = tile n y := by
  rw [← tile_parent hmn x, ← tile_parent hmn y, h]

theorem center_congr (h : tile n x = tile n y) : center n x = center n y := by
  rw [center, center, h]

theorem inside_cell (n : ℕ) (x : Site) : Inside (center n x) ((2 : ℝ) ^ n / 2) (point x) := by
  intro i
  obtain ⟨hl, hu⟩ := tile_iff.mp (show tile n x = tile n x from rfl) i
  have hl' : (tile n x i : ℝ) * 2 ^ n ≤ x i := by exact_mod_cast hl
  have hu' : (x i : ℝ) < (tile n x i : ℝ) * 2 ^ n + 2 ^ n := by exact_mod_cast hu
  change |(x i : ℝ) - ((tile n x i : ℝ) + 1 / 2) * 2 ^ n| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hl', hu']

theorem center_near (n : ℕ) (x : Site) : ‖point x - center n x‖ ≤ (2 : ℝ) ^ n := by
  simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using (inside_cell n x).norm_sub

theorem enlarged_self (hK : 1 / 2 ≤ K) (n : ℕ) (b : Site) : enlarged K n b b :=
  (inside_cell n b).mono (by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hK) (by positivity))

theorem enlarged_mono (h : enlarged K n b z) (hKL : K ≤ L) : enlarged L n b z :=
  Inside.mono h (mul_le_mul_of_nonneg_right hKL (by positivity))

theorem dyadic_le (h : m ≤ n) : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n :=
  pow_le_pow_right₀ one_le_two h

/-- Even if exponents are skipped, hitting the inner box implies that the
outer box has been hit by the same step. -/
theorem enlarged_nested (hK : 2 ≤ K) (hmn : m ≤ n)
    (h : enlarged K m b z) : enlarged K n b z := by
  rcases hmn.eq_or_lt with rfl | hlt
  · exact h
  have hd := dyadic_le hlt
  rw [pow_succ] at hd
  refine (((inside_cell n b).trans (inside_cell m b).symm).trans h).mono ?_
  have hd' := mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr (dyadic_le hlt.le))
  linarith only [hd, hd', show 0 < (2 : ℝ) ^ m by positivity]

/-- The widened stopping box around b contains the original one around
the center of its child. -/
theorem enlarged_wide (h : enlarged K n b z) :
    Inside (point b) ((K + 4) * (2 : ℝ) ^ n) (point z) := by
  refine ((inside_cell n b).symm.trans h).mono ?_
  linarith only [show 0 < (2 : ℝ) ^ n by positivity]

theorem enlarged_congr (h : tile n x = tile n y) :
    enlarged K n x z ↔ enlarged K n y z := by
  rw [enlarged, enlarged, center_congr h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
end
