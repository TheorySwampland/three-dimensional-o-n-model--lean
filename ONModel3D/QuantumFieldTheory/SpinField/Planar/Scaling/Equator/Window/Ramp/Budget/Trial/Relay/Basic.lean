module

public import ONModel3D.Definition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two answers of a clipped planar trial. The law is a density
with respect to two independent fair signs. Its coordinate means recover
the clipped vector exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory

/-- Squared Hellinger distance with the full square convention. -/
def loss {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (k r : Ω → ℝ) : ℝ :=
  ∫ x, (Real.sqrt (k x) - Real.sqrt (r x)) ^ 2 ∂μ

theorem loss_nonneg {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (k r : Ω → ℝ) :
    0 ≤ loss μ k r := integral_nonneg fun _ => sq_nonneg _

abbrev Bit := Fin 2 → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

def answer (y : Bit) (i : Fin 2) : ℝ := sign (y i)

theorem abs_answer (y : Bit) (i : Fin 2) : |answer y i| = 1 := by
  unfold answer sign
  split <;> simp

/-- Continuous radial cutoff at radius one quarter, also defined at the origin. -/
def clipped (u : SpinSpace 2) (i : Fin 2) : ℝ := u i / max 1 (4 * ‖u‖)

private theorem denom_pos (u : SpinSpace 2) : 0 < max 1 (4 * ‖u‖) :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem continuous_clipped (i : Fin 2) : Continuous fun u => clipped u i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.div
    (continuous_const.max (continuous_const.mul continuous_id.norm)) fun u => (denom_pos u).ne'

theorem clipped_small (u : SpinSpace 2) (h : ‖u‖ ≤ 1 / 4) (i : Fin 2) :
    clipped u i = u i := by
  rw [clipped, max_eq_left (by linarith), div_one]

theorem abs_clipped (u : SpinSpace 2) (i : Fin 2) : |clipped u i| ≤ 1 / 4 := by
  rw [clipped, abs_div, abs_of_pos (denom_pos u), div_le_iff₀ (denom_pos u)]
  have hi : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  linarith [le_max_right (1 : ℝ) (4 * ‖u‖)]

/-- A second moment suffices to estimate the loss in the linear coefficient. -/
theorem clip_error (u : SpinSpace 2) (i : Fin 2) :
    |clipped u i - u i| ≤ 4 * ‖u‖ ^ 2 := by
  rcases le_total ‖u‖ (1 / 4) with h | h
  · rw [clipped_small u h, sub_self, abs_zero]
    positivity
  have hi : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hp := denom_pos u
  have hd : 1 ≤ max 1 (4 * ‖u‖) := le_max_left _ _
  have hs : (max 1 (4 * ‖u‖))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd
  rw [clipped, div_eq_mul_inv, ← mul_sub_one, abs_mul, abs_of_nonpos (sub_nonpos.mpr hs)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (by linarith [inv_pos.mpr hp])).trans ?_
  exact hi.trans (by nlinarith [mul_nonneg (norm_nonneg u) (sub_nonneg.mpr h)])

def law (v : Fin 2 → ℝ) (y : Bit) : ℝ := 1 + ∑ i, answer y i * v i

theorem law_bound {v : Fin 2 → ℝ} (hv : ∀ i, |v i| ≤ 1 / 4) (y : Bit) :
    1 / 2 ≤ law v y ∧ law v y ≤ 3 / 2 := by
  have h (i : Fin 2) : |answer y i * v i| ≤ 1 / 4 := by
    rw [abs_mul, abs_answer, one_mul]
    exact hv i
  rw [law, Fin.sum_univ_two]
  constructor <;> linarith [(abs_le.mp (h 0)).1, (abs_le.mp (h 0)).2,
    (abs_le.mp (h 1)).1, (abs_le.mp (h 1)).2]

theorem sum_bit (f : Bit → ℝ) :
    ∑ y, f y = f ![true,true] + f ![true,false] + (f ![false,true] + f ![false,false]) := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

theorem law_mass (v : Fin 2 → ℝ) : (∑ y, law v y) / 4 = 1 := by
  rw [sum_bit]
  simp [law, Fin.sum_univ_two, answer, sign]
  ring

theorem law_mean (v : Fin 2 → ℝ) (i : Fin 2) :
    (∑ y, answer y i * law v y) / 4 = v i := by
  rw [sum_bit]
  fin_cases i <;> simp [law, Fin.sum_univ_two, answer, sign] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
