module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer from a charge-two record. The inputs from the shell
comparison and the one-sided comparison are kept separate, and the
threshold in the latter may depend on the multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range

open Budget Filter

/-- Lower axial estimate at a single qualified radius, as in
`embedding/association/residence-power.md` (3). -/
def Shell (b g X : ℕ → ℝ) (p C : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ v : ℕ in atTop, Charge.Regular b (-p) C (2^v) →
    X (2^v) ≤ K * ((2 : ℝ)^v)^3 * g (2^v)

/-- The dyadic part of `spectrum/transfer.md` (2), with the starting
assumptions (1). T is chosen before m. -/
def Outward (b g X : ℕ → ℝ) (p C : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ T : ℝ, 0 < T ∧ ∀ m : ℕ, ∀ᶠ i : ℕ in atTop,
    Charge.Regular b (-p) C (2^i) →
    X (2^i) ≤ K * ((2 : ℝ)^i)^3 * g (2^i) →
    b (2^i) / g (2^i) ≤ T * (b (2^(i+m)) / g (2^(i+m)))

/-- A fixed-multiple comparison restricted to the *maximizing* radius.
The constant is uniform in the multiplier, the radius threshold is not. -/
def RecordTransfer (b g : ℕ → ℝ) (p T : ℝ) : Prop :=
  ∀ m : ℕ, ∀ᶠ i : ℕ in atTop, IsRecord (dyadicLog b) (-p) i →
    b (2^i) / g (2^i) ≤ T * (b (2^(i+m)) / g (2^(i+m)))

variable {b g X : ℕ → ℝ} {ρ p ε K T U C : ℝ} {i j v : ℕ}

theorem recordTransfer (hb : ∀ n, 0 < b n) (hm : Antitone b) (hp : 0 ≤ p)
    (hs : Shell b g X p ((2 : ℝ)^p)) (ho : Outward b g X p ((2 : ℝ)^p)) :
    ∃ T : ℝ, 0 < T ∧ RecordTransfer b g p T := by
  obtain ⟨K, hK, hk⟩ := hs
  obtain ⟨T, hT, ht⟩ := ho K hK
  refine ⟨T, hT, fun m => ?_⟩
  filter_upwards [hk, ht m] with i hi hu hr
  have hreg := regular_of_record hb hm hp hr
  exact hu hreg (hi hreg)

theorem RecordTransfer.bounded (ht : RecordTransfer b g p T) (L : ℕ) :
    ∀ᶠ v : ℕ in atTop, ∀ i ≤ v, v ≤ i + L → IsRecord (dyadicLog b) (-p) i →
      b (2^i) / g (2^i) ≤ T * (b (2^v) / g (2^v)) :=
  eventual_shift (P := fun i v => IsRecord (dyadicLog b) (-p) i →
    b (2^i) / g (2^i) ≤ T * (b (2^v) / g (2^v))) ht L

/-- The real loss in the ratio b/g is uniform in the fixed multiplier. -/
theorem log_transfer (hb : ∀ n, 0 < b n) (hg : ∀ n, 0 < g n) (hT : 0 < T)
    (ht : b (2^i) / g (2^i) ≤ T * (b (2^v) / g (2^v))) :
    dyadicLog b i - dyadicLog b v ≤ Real.logb 2 T + dyadicLog g i - dyadicLog g v := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos (hb _) (hg _)) ht
  rw [Real.logb_mul hT.ne' (div_pos (hb _) (hg _)).ne',
    Real.logb_div (hb _).ne' (hg _).ne', Real.logb_div (hb _).ne' (hg _).ne'] at h
  unfold dyadicLog
  linarith only [h]

theorem log_volume (j : ℕ) : Real.logb 2 (((2 : ℝ)^j)^3) = 3 * (j : ℝ) := by
  rw [Real.logb_pow, logb_two_pow]
  norm_num

/-- Only an upper estimate is needed for g at an inner radius. -/
theorem log_axial (hg : ∀ n, 0 < g n) (hX : ∀ n, 0 < X n) (hK : 0 < K) (hU : 0 < U)
    (hl : X (2^v) ≤ K * ((2 : ℝ)^v)^3 * g (2^v))
    (hu : g (2^i) * ((2 : ℝ)^i)^3 ≤ U * X (2^i)) :
    dyadicLog g i - dyadicLog g v ≤
      Real.logb 2 U + Real.logb 2 K + (dyadicLog X i - dyadicLog X v) +
        3 * ((v : ℝ) - i) := by
  have hl' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (hX _) hl
  have hu' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hg _) (by positivity)) hu
  rw [Real.logb_mul (by positivity) (hg _).ne', Real.logb_mul hK.ne' (by positivity),
    log_volume] at hl'
  rw [Real.logb_mul (hg _).ne' (by positivity), log_volume,
    Real.logb_mul hU.ne' (hX _).ne'] at hu'
  unfold dyadicLog
  linarith only [hl', hu']

/-- Choose the smoothing exponent after the requested loss. -/
theorem smoothing_exponent (hρ : 0 < ρ) (hρ' : ρ < 3) (he : 0 < ε) :
    ∃ p : ℝ, ρ < p ∧ p < 3 ∧ (3 - p) * ρ ≤ ε * (p - ρ) := by
  let p := ρ * (3 + ε) / (ρ + ε)
  have hp : p * (ρ + ε) = ρ * (3 + ε) := div_mul_cancel₀ _ (by positivity)
  refine ⟨p, ?_, ?_, by linarith only [hp]⟩
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ ρ + ε by positivity)
    linarith only [hp, mul_pos (sub_pos.mpr hρ') hρ]
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ ρ + ε by positivity)
    linarith only [hp, mul_pos (sub_pos.mpr hρ') he]

/-- The factor (d/l)^(3-p) costs at most a fixed constant times
(s/d)^ε. Here s = 2^v, d = 2^j and l = 2^i. -/
theorem gap_loss (hp : ρ < p) (hp' : p < 3) (he : (3 - p) * ρ ≤ ε * (p - ρ))
    (hjv : j ≤ v)
    (hw : (p - ρ) * ((j : ℝ) - i) ≤ Real.logb 2 C + ρ * ((v : ℝ) - j)) :
    (3 - p) * ((j : ℝ) - i) ≤
      (3 - p) * Real.logb 2 C / (p - ρ) + ε * ((v : ℝ) - j) := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hp)
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr hp).ne']
  have hv : 0 ≤ (v : ℝ) - j := sub_nonneg.mpr (Nat.cast_le.mpr hjv)
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hp'.le),
    mul_le_mul_of_nonneg_right he hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range
end
