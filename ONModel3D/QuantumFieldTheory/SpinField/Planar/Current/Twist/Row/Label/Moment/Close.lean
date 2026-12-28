module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Absorb the two-chain feedback with an explicit constant and return
to the unnormalized clock and the actual magnetic pair masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge Chain

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {D : Finset α} {P : α → I} {y v : I}
    {M C w b g : ℝ} {m : ℕ}

theorem base_nonneg (hM : 0 ≤ M) (hw : 0 ≤ w) :
    0 ≤ base G q D P y v M w :=
  add_nonneg (div_nonneg (div_nonneg (diagonal_nonneg ..) zero_le_two) hM)
    (mul_nonneg hw (pairs_nonneg ..))

theorem budget_nonneg (hq : 0 ≤ q) (hM : 0 ≤ M) (hw : 0 ≤ w) :
    0 ≤ budget G q D P y v M w :=
  add_nonneg (base_nonneg hM hw) (mul_nonneg hw
    (coupled_nonneg G D P y v hq fun _ _ hr => power_nonneg _ _ hM _ hr))

theorem bridge_positive (hq : 0 ≤ q) (hM : 0 ≤ M) (m : ℕ) :
    0 ≤ see G q y v (timePower q D P M m) :=
  integral_nonneg_of_ae ((Marked.law_bound G y v hq).mono fun _ h =>
    power_nonneg _ _ hM _ h.2)

/-- The price of the zeroth paired moment does not involve the response
between the weak sites, even when they are the same site. -/
theorem close (hq : 0 ≤ q) (hu : q ≤ 1) (hM : 0 < M) (hw : 0 ≤ w)
    (hm : 3 ≤ m) (hC : 1 ≤ C)
    (h : expense G q D P y v w (timePower q D P M m) ≤ C * budget G q D P y v M w) :
    second G q D P y v ≤ price C * (M^2 * base G q D P y v M w) := by
  let F := timePower q D P M
  let H := diagonal G q D P y v / 2 / M
  let A := w * pairs G q D P y v
  let X := see G q y v (F m)
  let Y (j) := w * coupled G q D P y v (F j)
  have hH : 0 ≤ H := div_nonneg (div_nonneg (diagonal_nonneg ..) zero_le_two) hM.le
  have hA : 0 ≤ A := mul_nonneg hw (pairs_nonneg ..)
  have hY : 0 ≤ Y m := mul_nonneg hw
    (coupled_nonneg G D P y v hq fun _ _ hr => power_nonneg _ _ hM.le _ hr)
  have h₁ : second G q D P y v / M^2 ≤ H + X :=
    ordinary_square G D P y v hq hM (by omega : 2 ≤ m)
  have h₂ : 2*C*Y 2 ≤ (2*C)^3 * A + Y m := by
    have he := mul_le_mul_of_nonneg_left (coupled_square G D P y v hq hu hM hm hC) hw
    unfold A Y F
    linarith only [he]
  change X + Y m ≤ C * (H + A + Y 2) at h
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hX : 0 ≤ X := bridge_positive hq hM.le _
  have h₃ : X ≤ (2*C+(2*C)^3)*(H+A) := by
    linarith only [h,h₂,hY,hX,mul_nonneg (pow_nonneg (mul_nonneg zero_le_two hc) 3) hH]
  rw [mul_left_comm, ← div_le_iff₀' (by positivity : 0 < M^2)]
  change _ ≤ price C * (H+A)
  unfold price
  linarith only [h₁,h₃,hA]

/-- Relative second moment in the ordinary and double-charge units. -/
theorem raw (hq : 0 ≤ q) (hu : q ≤ 1) (hd : D.Nonempty) (hb : 0 < b) (hg : 0 < g)
    (hm : 3 ≤ m) (hC : 1 ≤ C)
    (h : expense G q D P y v ((D.card:ℝ)^2 * g)⁻¹ (timePower q D P (D.card*b) m) ≤
      C * budget G q D P y v (D.card*b) ((D.card:ℝ)^2 * g)⁻¹) :
    second G q D P y v ≤ price C * D.card * b *
      (diagonal G q D P y v + b / (D.card * g) * pairs G q D P y v) := by
  have hn : 0 < (D.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hd
  refine (close hq hu (by positivity) (by positivity) hm hC h).trans ?_
  rw [mul_assoc (price C), mul_assoc (price C)]
  refine mul_le_mul_of_nonneg_left ?_ (price_pos hC).le
  calc
    _ = D.card*b*(diagonal G q D P y v/2 + b/(D.card*g)*pairs G q D P y v) := by
      unfold base
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_self (diagonal_nonneg ..) (by norm_num)) le_rfl) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
