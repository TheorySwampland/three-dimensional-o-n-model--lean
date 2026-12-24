module

public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Blend
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Load
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Merge
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Power
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Finiteness

/-! The mean square of a random array on a cube, with weights cut off at a
threshold. Its fourth moment of the average and its energy are small, and the
result has a power above one of the small parameter,
continuity/scalar-variance/shell.md (10) and (11). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Site → Ω → ℝ}
  {W : LatticeBond → Ω → ℝ} {τ : ℝ} {a : Site} {m : ℕ}

theorem ofReal_mean (hm : 0 < m) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (mean (cube a m) f) =
      (∑ x ∈ cube a m, ENNReal.ofReal (f x)) / (m:ℝ≥0∞) ^ 3 := by
  have h : (0:ℝ) < (m:ℝ) ^ 3 := pow_pos (by exact_mod_cast hm) 3
  rw [mean, cube_card_real, ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_sum_of_nonneg fun x _ => hf x,
    ENNReal.ofReal_pow (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

/-- The bound of the mean in extended nonnegative numbers. -/
theorem ofReal_parts_le {M H s z c : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hc : 0 ≤ c) : ENNReal.ofReal (2 * (M ^ 2 * H) + 2 * (H ^ (17/30 : ℝ) * ((2 * M) ^ (1/10 : ℝ) *
      (c * (s * z ^ (1/57 : ℝ)) ^ (19/20 : ℝ))))) ≤
        2 * (ENNReal.ofReal M ^ (2:ℝ) * ENNReal.ofReal H) + 4 * ENNReal.ofReal c *
          (ENNReal.ofReal H ^ (17/30 : ℝ) * (ENNReal.ofReal M ^ (1/10 : ℝ) *
            (ENNReal.ofReal s * ENNReal.ofReal z ^ (1/57 : ℝ)) ^ (19/20 : ℝ))) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hM, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_rpow_of_nonneg hH (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_mul hs,
    ← ENNReal.ofReal_rpow_of_nonneg hz (by norm_num), ENNReal.ofReal_ofNat, ENNReal.rpow_two]
  refine add_le_add le_rfl ?_
  have h4 : (2 * ENNReal.ofReal M) ^ (1/10 : ℝ) ≤ 2 * ENNReal.ofReal M ^ (1/10 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    refine mul_le_mul_left ?_ _
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (one_le_two (α := ℝ≥0∞))
      (by norm_num : (1/10 : ℝ) ≤ 1)
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_left h4 _) _) _).trans (le_of_eq ?_)
  ring

theorem card_bondsIn_le (a : Site) (m : ℕ) : ((bondsIn (cube a m)).card : ℝ≥0∞) ≤ 3 * (m:ℝ≥0∞) ^ 3 := by
  have h := sum_bondsIn_fst (Q := cube a m) (F := fun _ => 1) fun _ => zero_le_one
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, cube_card] at h
  exact_mod_cast h

/-- The weight below the threshold as a real number. -/
def cut (D : Site → Ω → ℝ) (τ : ℝ) (ω : Ω) (x : Site) : ℝ := if D x ω ≤ τ then D x ω else 0

omit [MeasurableSpace Ω] in
theorem ofReal_cut (x : Site) (ω : Ω) : ENNReal.ofReal (cut D τ ω x) = tame D τ x ω := by
  classical
  rw [cut, tame, Set.indicator_apply]
  by_cases h : D x ω ≤ τ <;> simp [h]

/-- The four random variables of a cube. -/
def bulkLoad (D : Site → Ω → ℝ) (τ : ℝ) (a : Site) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (∑ x ∈ cube a m, tame D τ x ω ^ (30/17 : ℝ)) / (m:ℝ≥0∞) ^ 3

def bulkMean (V : Site → Ω → ℝ) (a : Site) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (∑ x ∈ cube a m, ‖V x ω‖ₑ) / (m:ℝ≥0∞) ^ 3

def bulkSlope (W : LatticeBond → Ω → ℝ) (V : Site → Ω → ℝ) (a : Site) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (∑ e ∈ bondsIn (cube a m), ENNReal.ofReal ((V (target e) ω - V e.1 ω) ^ 2 / W e ω)) / m

def bulkStrain (W : LatticeBond → Ω → ℝ) (a : Site) (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (∑ e ∈ bondsIn (cube a m), ENNReal.ofReal (W e ω) ^ 57) / (m:ℝ≥0∞) ^ 3

omit [MeasurableSpace Ω] in
/-- The weighted square in one environment. -/
theorem sum_tame_le (hm : 0 < m) {ω : Ω} (hD : ∀ x, 1 ≤ D x ω) (hW : ∀ e, 0 < W e ω)
    (V : Site → Ω → ℝ) : ∑ x ∈ cube a m, tame D τ x ω * ‖V x ω‖ₑ ^ (2:ℝ) ≤ (m:ℝ≥0∞) ^ 3 *
      (2 * (bulkMean V a m ω ^ (2:ℝ) * bulkLoad D τ a m ω) +
        4 * ENNReal.ofReal (sobolevConst (57/29) ^ (19/10 : ℝ)) * (bulkLoad D τ a m ω ^ (17/30 : ℝ) *
          (bulkMean V a m ω ^ (1/10 : ℝ) *
            (bulkSlope W V a m ω * bulkStrain W a m ω ^ (1/57 : ℝ)) ^ (19/20 : ℝ)))) := by
  let Q := cube a m
  let u (x : Site) : ℝ := V x ω
  let d (x : Site) : ℝ := cut D τ ω x
  let w (e : LatticeBond) : ℝ := W e ω
  have hd (x : Site) : d x = 0 ∨ 1 ≤ d x := by
    simp only [d, cut]
    split_ifs
    exacts [.inr (hD x), .inl rfl]
  have hd0 (x : Site) : 0 ≤ d x := (hd x).elim (fun h => h.ge) fun h => zero_le_one.trans h
  have h0 : (m:ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast hm.ne')
  have h1 : (m:ℝ≥0∞) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hL : ENNReal.ofReal (mean Q fun x => d x ^ (30/17 : ℝ)) = bulkLoad D τ a m ω := by
    rw [ofReal_mean hm fun x => Real.rpow_nonneg (hd0 x) _, bulkLoad]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← ofReal_cut, ENNReal.ofReal_rpow_of_nonneg (hd0 x) (by norm_num)]
  have hM : ENNReal.ofReal (mean Q fun x => |u x|) = bulkMean V a m ω := by
    rw [ofReal_mean hm fun x => abs_nonneg _, bulkMean]
    simp only [Real.eNorm_eq_ofReal_abs]
    rfl
  have hS : ENNReal.ofReal (slack a m w u) = bulkSlope W V a m ω := by
    rw [slack, ENNReal.ofReal_div_of_pos hm0, ENNReal.ofReal_natCast, bulkSlope,
      ENNReal.ofReal_sum_of_nonneg fun e _ => div_nonneg (sq_nonneg _) (hW e).le]
    simp only [Geometry.slope, sq_abs]
    rfl
  have hZ : ENNReal.ofReal (strain a m w) = bulkStrain W a m ω := by
    rw [strain, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg m),
      ENNReal.ofReal_natCast, bulkStrain, ENNReal.ofReal_sum_of_nonneg fun e _ =>
        pow_nonneg (hW e).le _]
    simp only [ENNReal.ofReal_pow (hW _).le]
  have hmn : 0 ≤ mean Q fun x => |u x| := mean_nonneg fun x _ => abs_nonneg _
  have hln : 0 ≤ mean Q fun x => d x ^ (30/17 : ℝ) := mean_nonneg fun x _ => Real.rpow_nonneg (hd0 x) _
  have hsn : 0 ≤ slack a m w u := slack_nonneg hW u
  have hzn : 0 ≤ strain a m w := strain_nonneg hW
  have hcn : 0 ≤ sobolevConst (57/29) := (sobolevConst_pos (by norm_num) (by norm_num)).le
  have h2 := ENNReal.ofReal_le_ofReal (mean_heavy (a := a) hm hd hW u)
  have h3 : ∑ x ∈ cube a m, tame D τ x ω * ‖V x ω‖ₑ ^ (2:ℝ) =
      (m:ℝ≥0∞) ^ 3 * ENNReal.ofReal (mean Q fun x => d x * u x ^ 2) := by
    rw [ofReal_mean hm fun x => mul_nonneg (hd0 x) (sq_nonneg _), ENNReal.mul_div_cancel h0 h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_mul (hd0 x), ofReal_cut, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  rw [h3, ← hL, ← hM, ← hS, ← hZ]
  exact mul_le_mul_right (h2.trans (ofReal_parts_le hmn hln hsn hzn (Real.rpow_nonneg hcn _))) _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
