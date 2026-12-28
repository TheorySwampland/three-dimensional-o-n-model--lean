module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Excess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Expected excess at the mixed reference law

The Gaussian sheet contributes only to the signed moment. The
cutoff cost is paid just for the finitely many magnetic pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open Signs Signs.Tail

def allowance (v b : ℝ) (r : ℕ) (L : Finset Tag) (q : ℕ) : ℝ :=
  ((8 / v) ^ 2 * b) ^ (2 ^ r) + (8 / v) * (4 * L.card * rate q)

theorem allowance_nonneg {v b : ℝ} (hv : 0 < v) (hb : 0 ≤ b) (r : ℕ)
    (L : Finset Tag) (q : ℕ) : 0 ≤ allowance v b r L q := by
  have := rate_nonneg q
  unfold allowance
  positivity

theorem charge {v t s d : ℝ} (hv : 0 < v) (h : |t - s| ≤ d) (r : ℕ) :
    ENNReal.ofReal (excess v t) ≤
      ENNReal.ofReal ((8/v)^2) ^ (2^r) * ENNReal.ofReal (s^2) ^ (2^r) +
        ENNReal.ofReal (8/v) * ENNReal.ofReal d := by
  have hd := (abs_nonneg _).trans h
  have he := excess_split hv (show 1 ≤ 2 * 2^r by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) s (t-s)
  rw [show s + (t-s) = t by ring,pow_mul,← div_mul_eq_mul_div,← div_mul_eq_mul_div,mul_pow,sq_abs,
    mul_pow] at he
  have ht := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity)))
  rw [← ENNReal.ofReal_pow (sq_nonneg _),← ENNReal.ofReal_pow (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ht

variable {μ : Channel.State} (X : ℝ) (D : Finset White.Tag) (A : Finset Tag)
    {L : Finset Tag} {q : ℕ} {m : Tag → ℝ} {B : Tag → Tag → ℝ}

theorem fee_le (hs : Small L m B q) (hw : WordBound μ L m B)
    (hB : ∀ i j, B i j = B j i) (hq : Even q) (hn : L.card * rate q ≤ 1 / 2) :
    (∫⁻ p, ENNReal.ofReal (fee μ X D A L q p) ∂referenceLaw) ≤
      ENNReal.ofReal (4 * L.card * rate q) := by
  rw [fee_mass]
  conv_lhs => lhs; rw [← ENNReal.ofReal_ofNat (n := 2)]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  linarith [(hs.loss_bound hw hB hq).trans (loss_linear hn)]

theorem expected_le {g f : Output → ℝ} {b v : ℝ} {r : ℕ}
    (hv : 0 < v) (hb : 0 ≤ b)
    (hd : ∀ p, |g p - f p| ≤ fee μ X D A L q p)
    (he : (∫⁻ p, ENNReal.ofReal (f p ^ 2) ^ (2 ^ r) ∂referenceLaw) ≤
      ENNReal.ofReal b ^ (2 ^ r))
    (hc : (∫⁻ p, ENNReal.ofReal (fee μ X D A L q p) ∂referenceLaw) ≤
      ENNReal.ofReal (4 * L.card * rate q)) :
    (∫⁻ p, ENNReal.ofReal (excess v (g p)) ∂referenceLaw) ≤
      ENNReal.ofReal (allowance v b r L q) := by
  have ht := lintegral_mono (μ := referenceLaw) fun p => charge hv (hd p) r
  have hm : Measurable fun p => ENNReal.ofReal (8/v) * ENNReal.ofReal (fee μ X D A L q p) :=
    measurable_const.mul (measurable_fee ..).ennreal_ofReal
  rw [lintegral_add_right _ hm,lintegral_const_mul' _ _ (by finiteness),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at ht
  have := rate_nonneg q
  apply ht.trans
  rw [allowance,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (mul_nonneg (sq_nonneg (8/v)) hb),ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 8/v),mul_pow]
  exact add_le_add (mul_le_mul_right he _) (mul_le_mul_right hc _)

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
