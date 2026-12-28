module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Jet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Exponential errors on a common integer depth and the logarithmic graph window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {ι T : Type*} [NormedAddCommGroup T] {l : Filter ι} {a : ι → ℝ}

/-- The logarithmic window log(e/a). -/
def window (a : ι → ℝ) (s : ι) := 1 - log (a s)

/-- Common integer depth chosen after the complexity cutoff. -/
def depth (a : ι → ℝ) (D : ℕ) (s : ι) := ⌈(D : ℝ) * window a s⌉₊

/-- The speed contains a positive time tail, so the logarithm is defined
even at zero letter displacement. -/
structure PositiveScale (l : Filter ι) (a : ι → ℝ) : Prop where
  pos : ∀ᶠ s in l, 0 < a s
  zero : Tendsto a l (𝓝 0)

theorem Small.positive {E : Type*} [NormedAddCommGroup E] {y : ι → E} {w : ι → ℝ}
    (h : Small l y w) (hw : ∀ᶠ s in l, 0 < w s) {M : ℕ} (hM : 0 < M) :
    PositiveScale l (scale y w M) :=
  ⟨hw.mono fun _ hs => add_pos_of_nonneg_of_pos (norm_nonneg _) (pow_pos hs _),
    h.scale_zero hM⟩

theorem PositiveScale.large (h : PositiveScale l a) : ∀ᶠ s in l, 1 ≤ window a s := by
  filter_upwards [h.pos, h.zero.eventually_le_const zero_lt_one] with s hs hu
  unfold window
  linarith only [Real.log_nonpos hs.le hu]

theorem lower_depth (a : ι → ℝ) (D : ℕ) (s : ι) :
    D * window a s ≤ depth a D s := Nat.le_ceil _

theorem PositiveScale.upper_depth (h : PositiveScale l a) (D : ℕ) :
    ∀ᶠ s in l, (depth a D s : ℝ) ≤ (D+1 : ℝ) * window a s := by
  filter_upwards [h.large] with s hs
  have hz := zero_le_one.trans hs
  rw [add_mul, one_mul]
  exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) hz)).le.trans
    (add_le_add_right hs _)

theorem PositiveScale.exponent (h : PositiveScale l a) (R : ℕ) {g : ι → ℝ}
    (hg : ∀ᶠ s in l, g s ≤ -(R : ℝ) * window a s) :
    (fun s => exp (g s)) =O[l] fun s => a s ^ R := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [h.pos, hg] with s hs he
  rw [Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ exp ((R : ℝ) * log (a s)) := by
      apply Real.exp_le_exp.mpr
      unfold window at he
      linarith only [he, Nat.cast_nonneg (α := ℝ) R]
    _ = a s ^ R := by rw [Real.exp_natCast_mul, Real.exp_log hs]

theorem PositiveScale.growth (h : PositiveScale l a) (b : ℕ) {g : ι → ℝ}
    (hg : ∀ᶠ s in l, g s ≤ (b : ℝ) * window a s) :
    ∀ᶠ s in l, exp (g s) * a s ^ b ≤ exp b := by
  filter_upwards [h.pos, hg] with s hs he
  have hp : a s ^ b = exp ((b : ℝ) * log (a s)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hs]
  rw [hp, ← Real.exp_add, Real.exp_le_exp]
  unfold window at he
  linarith only [he]

/-- A fixed exponential loss on the retained graphs is absorbed by
increasing the requested precision before the final order is selected. -/
theorem PositiveScale.pay (h : PositiveScale l a) {C : ℝ} {b : ℕ} (hb : C ≤ b) (R : ℕ)
    {u : ι → T} (hu : u =O[l] fun s => a s ^ (b+R)) :
    (fun s => exp (C * window a s) * ‖u s‖) =O[l] fun s => a s ^ R := by
  have he := h.growth b (g := fun s => C * window a s)
    (h.large.mono fun _ hs => mul_le_mul_of_nonneg_right hb (zero_le_one.trans hs))
  refine ((isBigO_refl _ l).mul hu.norm_left).trans ?_
  apply IsBigO.of_bound (exp b)
  filter_upwards [he, h.pos] with s hs hp
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hp.le _)),
    Real.norm_of_nonneg (pow_nonneg hp.le _), pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le _)

/-- A graph cutoff or common depth bounded below by D windows gives
arbitrarily high accuracy by increasing the fixed integer D. -/
theorem PositiveScale.decay (h : PositiveScale l a) {c : ℝ} (hc : 0 < c)
    {J : ℕ → ι → ℝ} (hJ : ∀ D s, D * window a s ≤ J D s) (R : ℕ) :
    ∀ᶠ D in atTop, (fun s => exp (-c * J D s)) =O[l] fun s => a s ^ R := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  filter_upwards [ht.eventually_ge_atTop (R : ℝ)] with D hD
  apply h.exponent
  filter_upwards [h.large] with s hs
  have h₁ := mul_le_mul_of_nonneg_left (hJ D s) hc.le
  have h₂ := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hs)
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact h₂.trans (by rwa [mul_assoc])

theorem PositiveScale.gain (h : PositiveScale l a) {c : ℝ} (hc : 0 < c)
    (C : ℝ) (R : ℕ) :
    ∀ᶠ D in atTop,
      (fun s => exp (C * window a s - c * depth a D s)) =O[l] fun s => a s ^ R := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc
  filter_upwards [ht.eventually_ge_atTop (C + R)] with D hD
  apply h.exponent
  filter_upwards [h.large] with s hs
  have h₁ := mul_le_mul_of_nonneg_left (lower_depth a D s) hc.le
  have h₂ := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hs)
  linarith only [h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
