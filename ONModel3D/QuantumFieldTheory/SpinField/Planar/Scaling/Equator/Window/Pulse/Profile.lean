module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The long repeated word and the two short words use the very same
four-step reading J. A width equal to the square of the cube root of h
balances both error terms before the dyadic estimate is applied. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open Real

/-- The same short-word value enters the lower and upper estimates. -/
def Words (q : ℝ → ℝ) (z C H E : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h < H → ∀ ε : ℝ, 0 < ε → ε < E → ∃ J : ℝ,
    z ≤ q (4 * h) + J / (4 * h) + C * √ε ∧
    J / (4 * h) ≤ 6 * (q (4 * h) - q (8 * h)) + C * h / ε

/-- The limiting finite-arm secants q and strip rate z. The step and
pulse-width thresholds H and E are common to all realization sequences. -/
structure Profile (q : ℝ → ℝ) (z B C H E : ℝ) : Prop where
  nonneg : ∀ u : ℝ, 0 < u → 0 ≤ q u
  bound : z ≤ B
  words : Words q z C H E

variable {q : ℝ → ℝ} {z B C H E : ℝ}

/-- The correction term for the signed deficit has power one third.
Only two scales of the same profile occur in the inequality. -/
theorem Profile.step (h : Profile q z B C H E) (hC : 0 ≤ C) (hE : 0 < E)
    (u : ℝ) (hu : 0 < u) (hu' : u < min H (min 1 (E ^ 3))) :
    7 * (z - q u) ≤ 6 * (z - q (2 * u)) + 2 * C * u ^ (1 / 3 : ℝ) := by
  let a := u / 4
  let r := a ^ (1 / 3 : ℝ)
  have ha : 0 < a := by unfold a; linarith
  have hau : a < u := by unfold a; linarith
  obtain ⟨haH, ha₁, haE⟩ : a < H ∧ a < 1 ∧ a < E ^ 3 := by
    simpa only [lt_min_iff] using hau.trans hu'
  have hr : 0 < r := rpow_pos_of_pos ha _
  have hr₃ : r ^ 3 = a := cube_root ha.le
  have hrE : r < E := by
    by_contra! he
    exact haE.not_ge ((pow_le_pow_left₀ hE.le he 3).trans_eq hr₃)
  have hr₁ : r ≤ 1 := Real.rpow_le_one ha.le ha₁.le (by norm_num)
  have he : r ^ 2 < E := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hr.le hr₁).trans_lt hrE
  obtain ⟨J, hl, hs⟩ := h.words a ha haH (r ^ 2) (sq_pos_of_pos hr) he
  have hcost : C * a / r ^ 2 = C * r := by
    apply (div_eq_iff (sq_pos_of_pos hr).ne').mpr
    rw [← hr₃]
    ring
  have h₄ : 4 * a = u := by unfold a; ring
  have h₈ : 8 * a = 2 * u := by unfold a; ring
  rw [h₄, Real.sqrt_sq hr.le] at hl
  rw [h₄, h₈, hcost] at hs
  have hru : r ≤ u ^ (1 / 3 : ℝ) := rpow_le_rpow ha.le hau.le (by norm_num)
  linarith only [hl, hs, mul_le_mul_of_nonneg_left hru hC]

/-- Choose a uniform constant before the profile and the arm length.
The resulting exponent is exactly the logarithm to base two of 7/6. -/
theorem profile_bound (hB : 0 ≤ B) (hC : 0 ≤ C) (hH : 0 < H) (hE : 0 < E) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℝ → ℝ) (z : ℝ), Profile q z B C H E →
      ∀ u : ℝ, 0 < u → z - A * u ^ exponent ≤ q u := by
  obtain ⟨A, hA, ha⟩ := power_bound hB (mul_nonneg two_pos.le hC)
    (lt_min hH (lt_min zero_lt_one (pow_pos hE 3)))
  refine ⟨A, hA, fun q z h u hu => ?_⟩
  have he := ha (fun v => z - q v)
    (fun v hv => (sub_le_self _ (h.nonneg v hv)).trans h.bound) (h.step hC hE) u hu
  exact sub_le_comm.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
