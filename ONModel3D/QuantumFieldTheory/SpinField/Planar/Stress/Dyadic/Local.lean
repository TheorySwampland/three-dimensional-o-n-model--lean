module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Prediction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Free prediction at a fixed macroscopic distance

In the comparison with a fixed reference the initial support radius
varies with the true response. The bound for the initial finite maximum
and the decay estimate retain this radius until the scaling step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter Real
open scoped Topology

/-- The initial maximum at a fixed multiple of the support radius
is controlled by the prediction at that radius. -/
theorem initial_prediction_bound {ε D : ℝ} {r t : ℕ} {X : Observable}
    (hε : 0 ≤ ε) (ht : 0 < t) (hD : 0 ≤ D)
    (hcomp : ∀ k, r ≤ k → k ≤ t → prediction X k ≤ D * prediction X r) :
    PredictionBound ε r t X ((t : ℝ) ^ 3 * (D * prediction X r)) := by
  have hnn := mul_nonneg hD (prediction_nonneg X r)
  refine ⟨mul_nonneg (by positivity) hnn, fun k hr hk => ?_⟩
  have hh : ((k : ℝ) / t) ^ ε ≤ 1 :=
    rpow_le_one (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hk)) hε
  exact (mul_le_of_le_one_left (mul_nonneg (by positivity) (prediction_nonneg _ _)) hh).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 3)
      (hcomp k hr hk) (prediction_nonneg _ _) (by positivity))

/-- The true response incurs a polynomial loss in the log of the
inverse mesh fraction at the initial scale. -/
theorem initial_prediction_power {ε D A B C p q u : ℝ} {r t : ℕ} {X : Observable}
    (hε : 0 ≤ ε) (ht : 0 < t) (hD : 0 ≤ D) (hB : 0 < B) (hA : 0 ≤ A)
    (hsize : (t : ℝ) ≤ A * u * B ^ p)
    (hcomp : ∀ k, r ≤ k → k ≤ t → prediction X k ≤ D * prediction X r)
    (hstart : u ^ 3 * prediction X r ≤ C * B ^ q) :
    PredictionBound ε r t X (A ^ 3 * D * C * B ^ (q + p * 3)) := by
  apply (initial_prediction_bound hε ht hD hcomp).mono
  calc
    _ ≤ (A * u * B ^ p) ^ 3 * (D * prediction X r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 3)
        (mul_nonneg hD (prediction_nonneg _ _))
    _ = A ^ 3 * D * (B ^ p) ^ 3 * (u ^ 3 * prediction X r) := by ring
    _ ≤ A ^ 3 * D * (B ^ p) ^ 3 * (C * B ^ q) :=
      mul_le_mul_of_nonneg_left hstart (by positivity)
    _ = _ := by
      rw [rpow_add hB, rpow_mul hB.le, rpow_ofNat]
      ring

private theorem prediction_scale_change {η A B H C D p q h : ℝ} {n t : ℕ} {Y : Observable}
    (R : ℝ) (hR : 0 ≤ R) (hn : 0 < n) (hη : 0 < η) (hA : 0 < A)
    (hB : 0 < B) (hH : 0 < H) (hC : 0 < C) (hD : 0 < D) (hh : 0 < h)
    (hratio : R ≤ H * n) (hsize : (t : ℝ) ≤ A * (R * h) * B ^ p)
    (hdecay : (n : ℝ) ^ 3 * prediction Y n ≤
      C * ((t : ℝ) / n) ^ η * (D * B ^ q)) :
    R ^ 3 * prediction Y n ≤
      (H ^ 3 * C * (A * H) ^ η * D) * (h ^ η * B ^ (q + p * η)) := by
  have ht : (t : ℝ) / n ≤ A * H * h * B ^ p := by
    rw [div_le_iff₀ (by positivity)]
    apply hsize.trans
    calc
      _ ≤ A * (H * n * h) * B ^ p :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hh.le) hA.le) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (H * n) ^ 3 * prediction Y n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hratio 3) (prediction_nonneg _ _)
    _ ≤ H ^ 3 * (C * ((t : ℝ) / n) ^ η * (D * B ^ q)) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ ≤ H ^ 3 * (C * (A * H * h * B ^ p) ^ η * (D * B ^ q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ht hη.le) hC.le)
          (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) hh.le,
        rpow_add hB, rpow_mul hB.le]
      ring

namespace ReportScaleBound

variable {h : ℕ → ℝ} {a δ : ℝ}

theorem tendsto_width_ratio (hh : ReportScaleBound h a δ) (p : ℝ) :
    Tendsto (fun n => h n * (1 + log (1 / h n)) ^ p) atTop (𝓝 0) := by
  have ht := hh.tendsto_zero.rpow_const (Or.inr (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  rw [zero_rpow (by norm_num)] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hh.positive, hh.tendsto_log.eventually_ge_atTop 0] with n hn hn'
    exact mul_nonneg hn.le (rpow_nonneg (add_nonneg zero_le_one hn') p)
  simpa only [rpow_one] using hh.absorb one_pos p

theorem eventual_window {t : ℕ → ℕ} {A ρ p : ℝ} (hh : ReportScaleBound h a δ)
    (hsize : ∀ᶠ R : ℕ in atTop, (t R : ℝ) ≤ A * (R * h R) * (1 + log (1 / h R)) ^ p)
    (hρ : 0 < ρ) : ∀ᶠ R : ℕ in atTop, t R ≤ ⌊ρ * R⌋₊ := by
  have ht := (hh.tendsto_width_ratio p).const_mul A
  rw [mul_zero] at ht
  filter_upwards [hsize, ht.eventually_le_const hρ] with R hR hR'
  apply Nat.le_floor
  apply hR.trans
  calc
    _ = A * (h R * (1 + log (1 / h R)) ^ p) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hR' (Nat.cast_nonneg R)

/-- Formula (4). A support growing as `R h_R M_R` fits inside every
fixed positive fraction of `R`. The comparison is uniform over this
support and its loss is absorbed by half the decay exponent. -/
theorem local_prediction {ε η A C D J p q : ℝ} {r t : ℕ → ℕ}
    {X Y : ℕ → Observable} (hh : ReportScaleBound h a δ)
    (hε : 0 ≤ ε) (hη : 0 < η) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (hJ : 0 < J)
    (hs : ∀ᶠ R in atTop, 0 < r R ∧ r R ≤ t R)
    (hsize : ∀ᶠ R : ℕ in atTop, (t R : ℝ) ≤ A * (R * h R) * (1 + log (1 / h R)) ^ p)
    (hcomp : ∀ᶠ R in atTop, ∀ k, r R ≤ k → k ≤ t R →
      prediction (X R) k ≤ D * prediction (X R) (r R))
    (hstart : ∀ᶠ R : ℕ in atTop, ((R : ℝ) * h R) ^ 3 * prediction (X R) (r R) ≤
      C * (1 + log (1 / h R)) ^ q)
    (hdecay : ∀ᶠ R in atTop, ∀ n, t R ≤ n → ∀ M, PredictionBound ε (r R) (t R) (X R) M →
      PredictionBound ε (r R) n (Y R) (J * ((t R : ℝ) / n) ^ η * M))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop, (R : ℝ) ^ 3 * prediction (Y R) ⌊ρ * R⌋₊ ≤
      K * h R ^ (η / 2) := by
  let H := 2 / ρ
  have hH : 0 < H := by unfold H; positivity
  have ht : Tendsto (fun R : ℕ => ρ * (R : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  refine ⟨H ^ 3 * J * (A * H) ^ η * (A ^ 3 * D * C), by positivity, ?_⟩
  filter_upwards [hs, hsize, hcomp, hstart, hdecay, hh.positive,
    hh.tendsto_log.eventually_ge_atTop 0, hh.eventual_window hsize hρ,
    ht.eventually_ge_atTop 1, hh.absorb hη (q + p * 3 + p * η)] with
    R hrt ha hd hc hj hp hb htn hρR he
  have hB : 0 < 1 + log (1 / h R) := add_pos_of_pos_of_nonneg one_pos hb
  have hinit := initial_prediction_power hε (hrt.1.trans_le hrt.2) hD.le hB hA.le ha hd hc
  have hn := Nat.floor_pos.mpr hρR
  have hbound := (hj _ htn _ hinit).last (hrt.2.trans htn) hn
  have hratio : (R : ℝ) ≤ H * (⌊ρ * R⌋₊ : ℝ) := by
    unfold H
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith only [Nat.div_two_lt_floor hρR]
  apply (prediction_scale_change _ (Nat.cast_nonneg R) hn hη hA hB hH hJ
    (by positivity) hp hratio ha hbound).trans
  exact mul_le_mul_of_nonneg_left he (by positivity)

end ReportScaleBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
