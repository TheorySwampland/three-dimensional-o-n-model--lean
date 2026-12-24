module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Lower
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Repeated doubling from a small angle. The loss of angle in each step is
exponentially small in the inverse rate of the third colour -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

/-- The normalized integral with the additional weight of the third colour. -/
def relative (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (δ : ℝ) (α : E → ℝ) (r : ℝ) : ℝ :=
  (bright a b c u v J h δ fun e => r * α e).toReal / total a u v J h

/-- The quotient of consecutive angles. -/
def shrink (δ : ℝ) : ℝ := (1 - loss δ) / 2

theorem one_le_relative (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) (r : ℝ) :
    1 ≤ relative (N := N) a b c u v J h δ α r := by
  rw [relative, one_le_div total_pos]
  refine (ENNReal.ofReal_le_iff_le_toReal (bright_ne_top hab hac hbc hJ hh h0 _)).mp ?_
  exact (base_eq hab hac hbc hJ hh).symm.trans_le (base_le_bright hJ hh h0 _)

/-- One doubling of the angle. -/
theorem relative_double (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1/32) (r : ℝ) :
    relative (N := N) a b c u v J h δ α (shrink δ * r) ^ 4 ≤ relative a b c u v J h δ α r := by
  have hd := bright_double (N := N) (u := u) (v := v) hab hac hbc hJ hh h0 h1 fun e => r / 2 * α e
  have e1 : (fun e => (1 - loss δ) * (r / 2 * α e)) = fun e => shrink δ * r * α e := by
    funext e
    rw [shrink]
    ring
  have e2 : (fun e => 2 * (r / 2 * α e)) = fun e => r * α e := by
    funext e
    ring
  rw [e1, e2, base_eq hab hac hbc hJ hh] at hd
  have hz : 0 < total (N := N) a u v J h := total_pos
  have hf := bright_ne_top (N := N) (u := u) (v := v) hab hac hbc hJ hh h0 fun e => r * α e
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hd
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow] at h2
  change _ ≤ _ * (ENNReal.ofReal (total (N := N) a u v J h)).toReal ^ 3 at h2
  rw [ENNReal.toReal_ofReal hz.le] at h2
  rw [relative, relative, div_pow, div_le_div_iff₀ (pow_pos hz 4) hz]
  calc
    _ ≤ ((bright a b c u v J h δ fun e => r * α e).toReal * total (N := N) a u v J h ^ 3) *
        total (N := N) a u v J h := mul_le_mul_of_nonneg_right h2 hz.le
    _ = _ := by ring

theorem log_relative_iterate (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1/32) (r : ℝ) (j : ℕ) :
    4 ^ j * Real.log (relative (N := N) a b c u v J h δ α (shrink δ ^ j * r)) ≤
      Real.log (relative a b c u v J h δ α r) := by
  have hp (r : ℝ) : 0 < relative (N := N) a b c u v J h δ α r :=
    zero_lt_one.trans_le (one_le_relative hab hac hbc hJ hh h0 r)
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := Real.log_le_log (pow_pos (hp _) 4)
      (relative_double (N := N) (u := u) (v := v) (α := α) hab hac hbc hJ hh h0 h1 (shrink δ ^ j * r))
    rw [Real.log_pow, ← mul_assoc, ← pow_succ'] at h2
    refine le_trans ?_ ih
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)

theorem log_one_add_lower {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 3]

/-- The logarithm at a small angle. -/
theorem log_relative_small (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {S : Finset E} (h0 : ∀ e, e ∉ S → α e = 0) (h1 : ∀ e, |α e| ≤ 1)
    {K V : ℝ} (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V)
    {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    r ^ 2 / 2 * stiff (N := N) a b c u v J h δ α - r ^ 4 * (96 * δ ^ 3 * V ^ 4 * Real.exp (2 * K) +
      stiff (N := N) a b c u v J h δ α ^ 2 / 8) ≤ Real.log (relative a b c u v J h δ α r) := by
  let κ := stiff (N := N) a b c u v J h δ α
  let X := r ^ 2 / 2 * κ - 4 * δ ^ 3 * r ^ 4 * (24 * V ^ 4 * Real.exp (2 * K))
  have hκ : 0 ≤ κ := stiff_nonneg hab hac hbc hJ hh hδ.le α
  have hY : 0 ≤ 4 * δ ^ 3 * r ^ 4 * (24 * V ^ 4 * Real.exp (2 * K)) := by positivity
  have hz : 0 < total (N := N) a u v J h := total_pos
  have hg := one_le_relative (N := N) (u := u) (v := v) (α := α) hab hac hbc hJ hh hδ r
  have hb := bright_lower (N := N) (u := u) (v := v) hab hac hbc hJ hh h0 h1 hK hJK hV hS hδ r
  have hX : 1 + X ≤ relative (N := N) a b c u v J h δ α r := by
    rw [relative, le_div_iff₀ hz, mul_comm]
    refine (ENNReal.ofReal_le_iff_le_toReal ?_).mp hb
    exact bright_ne_top hab hac hbc hJ hh hδ _
  have hle : r ^ 2 / 2 * κ - r ^ 4 * (96 * δ ^ 3 * V ^ 4 * Real.exp (2 * K) + κ ^ 2 / 8) =
      X - (r ^ 2 / 2 * κ) ^ 2 / 2 := by
    simp only [X]
    ring
  change r ^ 2 / 2 * κ - r ^ 4 * (96 * δ ^ 3 * V ^ 4 * Real.exp (2 * K) + κ ^ 2 / 8) ≤ _
  rw [hle]
  by_cases hx : 0 ≤ X
  · have h2 : X ^ 2 ≤ (r ^ 2 / 2 * κ) ^ 2 := pow_le_pow_left₀ hx (sub_le_self _ hY) 2
    refine le_trans ?_ ((log_one_add_lower hx).trans (Real.log_le_log (by linarith) hX))
    linarith
  · have h2 := Real.log_nonneg hg
    have h3 := sq_nonneg (r ^ 2 / 2 * κ)
    linarith [not_le.mp hx]

/-- The gain of the third colour after `j` doublings. -/
theorem log_relative_lower (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {S : Finset E} (h0 : ∀ e, e ∉ S → α e = 0) (h1 : ∀ e, |α e| ≤ 1)
    {K V : ℝ} (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) (r : ℝ) (j : ℕ) :
    (1 - loss δ) ^ (2 * j) * (r ^ 2 / 2 * stiff (N := N) a b c u v J h δ α) -
      r ^ 4 / 4 ^ j * (96 * δ ^ 3 * V ^ 4 * Real.exp (2 * K) +
        stiff (N := N) a b c u v J h δ α ^ 2 / 8) ≤ Real.log (relative a b c u v J h δ α r) := by
  let κ := stiff (N := N) a b c u v J h δ α
  let Y := 96 * δ ^ 3 * V ^ 4 * Real.exp (2 * K) + κ ^ 2 / 8
  have hY : 0 ≤ Y := by positivity
  have h2 := log_relative_small (N := N) (u := u) (v := v) hab hac hbc hJ hh h0 h1 hK hJK hV hS hδ
    (shrink δ ^ j * r)
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 4 ^ j by positivity)
  refine le_trans ?_ (h3.trans (log_relative_iterate hab hac hbc hJ hh hδ hδ1 r j))
  have hl0 := loss_pos δ
  have hl1 := loss_lt_half hδ hδ1
  let q := 1 - loss δ
  have hq0 : 0 ≤ q := by
    simp only [q]
    linarith
  have hq1 : q ≤ 1 := by
    simp only [q]
    linarith
  have h4j : (4:ℝ) ^ j ≠ 0 := by positivity
  have h2j : (2:ℝ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
  have e0 : shrink δ ^ j = q ^ j / 2 ^ j := by rw [shrink, div_pow]
  have e1 : 4 ^ j * ((shrink δ ^ j * r) ^ 2 / 2 * κ) = q ^ (2 * j) * (r ^ 2 / 2 * κ) := by
    rw [e0, mul_comm 2 j, pow_mul]
    field_simp
    rw [← h2j]
    ring
  have e2 : 4 ^ j * ((shrink δ ^ j * r) ^ 4 * Y) = (q ^ j) ^ 4 * (r ^ 4 / 4 ^ j * Y) := by
    rw [e0]
    field_simp
    rw [← h2j]
    ring
  have h5 : (q ^ j) ^ 4 ≤ 1 := pow_le_one₀ (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1)
  have h6 : 0 ≤ r ^ 4 / 4 ^ j * Y := mul_nonneg (by positivity) hY
  have h7 := mul_le_of_le_one_left h6 h5
  change q ^ (2 * j) * (r ^ 2 / 2 * κ) - r ^ 4 / 4 ^ j * Y ≤
    4 ^ j * ((shrink δ ^ j * r) ^ 2 / 2 * κ - (shrink δ ^ j * r) ^ 4 * Y)
  rw [mul_sub, e1, e2]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
