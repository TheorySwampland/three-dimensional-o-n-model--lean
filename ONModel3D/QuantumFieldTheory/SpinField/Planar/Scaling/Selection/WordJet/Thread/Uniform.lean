module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-order moments of individual local rows suffice for the
drift estimate and for moments of every full prefix. The number of
rows can be any fixed polynomial in the logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread

open Finset Filter PowerSeries Real

variable {R Ω : Type*} [CommRing R] {N : RingSeminorm R} {s : Finset Ω}
    {w : Ω → ℝ} {v : Ω → Chain (PowerSeries R)} {n m d : ℕ} {r t K : ℝ}

theorem monotone_radius (hr : 0 ≤ r) (ht : r ≤ t) (f : PowerSeries R) :
    radius N m r f ≤ radius N m t f := by
  rw [radius_eq, radius_eq, abs_of_nonneg hr, abs_of_nonneg (hr.trans ht)]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr ht _) (apply_nonneg _ _)

/-- A fixed local observation at the unscaled radius. -/
def Chain.row (v : Chain (PowerSeries R)) (N : RingSeminorm R) (m : ℕ) (t : ℝ) :
    Option ℕ → ℝ
  | none => 1 + radius N m t (v.full 0)
  | some i => radius N m t (v.defect i) + radius N m t (v.added i) + radius N m t (v.near i)

theorem Chain.row_nonneg (v : Chain (PowerSeries R)) (N : RingSeminorm R) (m : ℕ)
    (t : ℝ) (i : Option ℕ) : 0 ≤ v.row N m t i := by
  cases i with
  | none => exact add_nonneg zero_le_one (apply_nonneg _ _)
  | some _ => exact add_nonneg (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (apply_nonneg _ _)

theorem Chain.localSize_le (v : Chain (PowerSeries R)) (N : RingSeminorm R) (m : ℕ)
    (ht : 1 ≤ t) (i : Option ℕ) : v.localSize N m i ≤ v.row N m t i := by
  cases i with
  | none => exact add_le_add le_rfl (monotone_radius zero_le_one ht _)
  | some _ => exact add_le_add (add_le_add (monotone_radius zero_le_one ht _)
      (monotone_radius zero_le_one ht _)) (monotone_radius zero_le_one ht _)

/-- Each test is on a single local prefix or on the initial row. -/
def Rows (s : Finset Ω) (w : Ω → ℝ) (v : Ω → Chain (PowerSeries R))
    (N : RingSeminorm R) (n m : ℕ) (t : ℝ) (d : ℕ) (K : ℝ) : Prop :=
  ∀ i ∈ (range n).insertNone, ∑ x ∈ s, w x * (v x).row N m t i ^ d ≤ K

theorem Rows.spread (h : Rows s w v N n m t d K) (hw : ∀ x ∈ s, 0 ≤ w x) :
    ∑ x ∈ s, w x * (v x).spread N n m t ^ d ≤ (n+1:ℝ)^(d+1) * K := by
  have hm := sum_moment hw insertNone_nonempty (fun x i => (v x).row N m t i)
    (fun x _ i _ => (v x).row_nonneg _ _ _ i) h
  rw [card_insertNone, card_range, Nat.cast_add, Nat.cast_one] at hm
  refine le_trans (sum_le_sum fun x hx => ?_) hm
  refine mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((v x).spread_nonneg _ _ _ _) ?_ _) (hw x hx)
  rw [sum_insertNone]
  refine le_add_of_nonneg_of_le ((v x).row_nonneg _ _ _ _) (sum_le_sum fun i _ => ?_)
  rw [Chain.row]
  exact add_le_add (le_add_of_nonneg_left (apply_nonneg _ _)) le_rfl

theorem Rows.prefix {i j p : ℕ}
    (h : Rows s w v N n m t ((j+1)*p) K) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hn : ∀ x ∈ s, (v x).Normalized n) (ht : 1 ≤ t) (hi : i ≤ n) (hj : j ≤ m) :
    ∑ x ∈ s, w x * N (coeff j ((v x).full i)) ^ p ≤
      2^((j+1)*p) * ((n+1:ℝ)^((j+1)*p+1) * K) := by
  refine Thread.moment hw v hn hi hj p (fun y hy => le_trans ?_ (h y hy))
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((v x).localSize_nonneg _ _ y) ((v x).localSize_le _ _ ht y) _) (hw x hx)

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {L : ι → ℕ} {B : ℕ}

/-- Pay all step-count factors with the spare half power. -/
theorem step_cost (ha : Meet.PositiveScale l a)
    (hl : ∀ᶠ s in l, (L s : ℝ) ≤ Meet.window a s ^ B) (d : ℕ) :
    ∀ᶠ s in l, 2^d * (((L s : ℝ)+1)^(d+1) * (√(a s))⁻¹) * a s ≤ 1 := by
  let U : ℝ := 2^d * 2^(d+1)
  have hU : 0 < U := by unfold U; positivity
  have hc := log_power ha (B*(d+1)) (by norm_num : (0:ℝ) < 1/2) (inv_pos.mpr hU)
  filter_upwards [ha.pos, ha.large, hc, hl] with x hx hwin he hlen
  rw [pow_mul, ← sqrt_eq_rpow] at he
  have hb : (L x : ℝ)+1 ≤ 2 * Meet.window a x ^ B := by
    linarith only [hlen, one_le_pow₀ (n := B) hwin]
  have hsq : (√(a x))⁻¹ * a x = √(a x) := by
    rw [inv_mul_eq_div, div_eq_iff (sqrt_pos.mpr hx).ne', mul_self_sqrt hx.le]
  have h₀ := mul_le_mul_of_nonneg_left he hU.le
  unfold U at h₀
  rw [mul_inv_cancel₀ (by positivity : (2:ℝ)^d * 2^(d+1) ≠ 0)] at h₀
  rw [mul_assoc, mul_assoc, hsq]
  refine le_trans ?_ h₀
  calc
    _ ≤ 2^d * ((2 * Meet.window a x ^ B)^(d+1) * √(a x)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hb _) (sqrt_nonneg _)) (by positivity)
    _ = _ := by rw [mul_pow (2:ℝ)]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread
