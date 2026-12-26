module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate.Flux.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Toll

/-! A common constant covers the two layer bounds and a crossing
in either orientation. The radii of the chosen leg and the remaining
negative legs are kept outside this constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Replica
open Collision.Ring (factor toll toll_nonneg)

variable {d m l q : ℕ} {T : ℝ}

private noncomputable def crossing (d : ℕ) (T : ℝ) :=
  2 * Real.exp (4 * Layer.cap T ^ 2) * Gate.fee d (3 * Layer.cap T) *
    (d : ℝ) * (32 * Layer.growth (Layer.cap T)) ^ (d+d)

private theorem crossing_nonneg (d : ℕ) (hT : 0 ≤ T) : 0 ≤ crossing d T := by
  have hc : 0 ≤ Layer.cap T := mul_nonneg (sq_nonneg _) hT
  have hf := Gate.fee_nonneg d (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hc)
  have hg := Layer.growth_pos hc
  unfold crossing
  positivity

theorem price_one (d : ℕ) {T : ℝ} (hT : 0 ≤ T) : 1 ≤ price d T :=
  le_add_of_nonneg_right (mul_nonneg
    (add_nonneg (add_nonneg (Layer.penalty_nonneg d hT) (Layer.ceiling_nonneg d T))
      (crossing_nonneg d hT)) (by positivity))

private theorem price_bound {x : ℝ} (hx : 0 ≤ x) (hq : q ≤ d+d)
    (hb : x ≤ Layer.penalty d T + Layer.ceiling d T + crossing d T) :
    x * 32 ^ q ≤ price d T :=
  (mul_le_mul hb (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) hq)
    (by positivity) (hx.trans hb)).trans (le_add_of_nonneg_left zero_le_one)

theorem penalty_le (hT : 0 ≤ T) (hq : q ≤ d+d) :
    Layer.penalty d T * 32 ^ q ≤ price d T :=
  price_bound (Layer.penalty_nonneg d hT) hq
    ((le_add_of_nonneg_right (Layer.ceiling_nonneg d T)).trans
      (le_add_of_nonneg_right (crossing_nonneg d hT)))

theorem ceiling_le (hT : 0 ≤ T) (hq : q ≤ d+d) :
    Layer.ceiling d T * 32 ^ q ≤ price d T :=
  price_bound (Layer.ceiling_nonneg d T) hq
    ((le_add_of_nonneg_left (Layer.penalty_nonneg d hT)).trans
      (le_add_of_nonneg_right (crossing_nonneg d hT)))

private theorem leg_powers {a : ℝ} (ha : 1 ≤ a) (hq : m+l.succ+q ≤ d+d) :
    32 * (a*32)^m * (a*32)^l * a^q ≤ (32*a)^(d+d) := by
  have h₀ := zero_le_one.trans ha
  have h₁ : 32 ≤ a * 32 := le_mul_of_one_le_left (by norm_num) ha
  have h₂ : a ≤ a * 32 := le_mul_of_one_le_right h₀ (by norm_num)
  calc
    _ ≤ (a*32) * (a*32)^m * (a*32)^l * (a*32)^q := by gcongr
    _ = (32*a)^(m+l.succ+q) := by rw [mul_comm 32 a, pow_add, pow_add, pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hq

private theorem crossing_le (Δ : ℝ) (hT : 0 ≤ T) (hl : l ≤ d) (hq : m+l+q ≤ d+d) :
    2 * toll d T Δ 1 1 m l q ≤ crossing d T := by
  cases l with
  | zero => simpa [toll, Gate.expense, Gate.cost] using crossing_nonneg d hT
  | succ l =>
    have hc : 0 ≤ Layer.cap T := mul_nonneg (sq_nonneg _) hT
    have hg := Layer.growth_one_le hc
    have hf := Gate.fee_nonneg d (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hc)
    have hleg := leg_powers hg hq
    let C := 2 * Real.exp (4 * Layer.cap T ^ 2) * Gate.fee d (3 * Layer.cap T)
    have hC : 0 ≤ C := by unfold C; positivity
    have ha := zero_le_one.trans hg
    refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hC)
      hleg (by positivity) (mul_nonneg hC (Nat.cast_nonneg _)))
    have ho : factor Δ 1 = 1 := by simp [factor]
    simp only [toll, Gate.expense, Gate.cost, ho, mul_one, Nat.succ_sub_one]
    ring

theorem toll_le (Δ : ℝ) (hT : 0 ≤ T) (hl : l ≤ d) (hq : m+l+q ≤ d+d) :
    2 * toll d T Δ 1 1 m l q * 32 ^ q ≤ price d T :=
  price_bound (mul_nonneg (by norm_num) (toll_nonneg hT zero_lt_one zero_lt_one))
    (by omega) ((crossing_le Δ hT hl hq).trans (le_add_of_nonneg_left
      (add_nonneg (Layer.penalty_nonneg d hT) (Layer.ceiling_nonneg d T))))

theorem toll_cost_at {ε u w : ℝ} (Γ : Ring.Gauge) (hT : 0 ≤ T) (hl : l ≤ d) (hq : m+l+q ≤ d+d)
    (hε : 0 < ε) (hu : 0 < u) (hw : 0 ≤ w) :
    2 * Ring.tollAt d T Γ ε u m l q * (32^q * w) ≤
      price d T * Γ.rate ε * Γ.rate u ^ (l-1) * w := by
  rw [Ring.toll_factor_at]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (toll_le 0 hT hl hq)
      (Γ.pos hε).le) (pow_nonneg (Γ.pos hu).le _)) hw)
  ring

theorem toll_cost_single_at {ε u w : ℝ} (Γ : Ring.Gauge) (hT : 0 ≤ T) (hl : l ≤ d)
    (hq : m+l+q ≤ d+d) (hε : 0 < ε) (hu : 0 < u) (hw : 0 ≤ w) :
    Ring.tollAt d T Γ ε u m l q * (32^q * w) ≤
      price d T * Γ.rate ε * Γ.rate u ^ (l-1) * w :=
  (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Ring.toll_nonneg_at (Γ := Γ) hT hε hu) (by norm_num : (1:ℝ) ≤ 2))
    (mul_nonneg (by positivity) hw)).trans (toll_cost_at Γ hT hl hq hε hu hw)

theorem toll_cost {ε u w : ℝ} (Δ : ℝ) (hT : 0 ≤ T) (hl : l ≤ d) (hq : m+l+q ≤ d+d)
    (hε : 0 < ε) (hu : 0 < u) (hw : 0 ≤ w) :
    2 * toll d T Δ ε u m l q * (32^q * w) ≤
      price d T * factor Δ ε * factor Δ u ^ (l-1) * w :=
  toll_cost_at (Ring.homogeneous Δ) hT hl hq hε hu hw

theorem toll_cost_single {ε u w : ℝ} (Δ : ℝ) (hT : 0 ≤ T) (hl : l ≤ d)
    (hq : m+l+q ≤ d+d) (hε : 0 < ε) (hu : 0 < u) (hw : 0 ≤ w) :
    toll d T Δ ε u m l q * (32^q * w) ≤
      price d T * factor Δ ε * factor Δ u ^ (l-1) * w :=
  toll_cost_single_at (Ring.homogeneous Δ) hT hl hq hε hu hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
