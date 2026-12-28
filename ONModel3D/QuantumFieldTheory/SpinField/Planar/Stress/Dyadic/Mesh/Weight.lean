module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights in the single-mirror transfer

The transfer power is chosen to match the decay of the mirror.
The factor from moving the wall is then independent of the mirror
distance. Cubic cell scaling leaves the strict gain unchanged.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {h : ℕ → ℝ} {A c ε γ : ℝ}

theorem cutoff_decay {a δ : ℝ} (hh : ReportScaleBound h a δ)
    (hc : 0 < c) (hγ : 1 < A * γ) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp (-(c * depth A (h n) ^ γ)) ≤ h n ^ p := by
  have hs := ((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp hh.tendsto_log).const_mul_atTop hc
  filter_upwards [hh.positive, hh.tendsto_log.eventually_gt_atTop 0,
    hs.eventually_ge_atTop p] with n hn hx he
  let x := log (1 / h n)
  change 0 < x at hx
  change p ≤ c * x ^ (A * γ - 1) at he
  have hu := mul_le_mul_of_nonneg_right he hx.le
  rw [mul_assoc, ← Real.rpow_add_one hx.ne', sub_add_cancel] at hu
  have hv : p * x ≤ c * depth A (h n) ^ γ := by
    rw [depth, ← Real.rpow_mul (show 0 ≤ 1 + x by positivity)]
    exact hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans hγ.le)) hc.le)
  rw [Real.rpow_def_of_pos hn, exp_le_exp]
  dsimp only [x] at hv
  rw [one_div, log_inv] at hv
  linarith only [hv]

theorem absorb_depth {a δ : ℝ} (hh : ReportScaleBound h a δ) (hε : 0 < ε)
    (A p : ℝ) :
    ∀ᶠ n in atTop, h n ^ ε * depth A (h n) ^ p ≤ h n ^ (ε / 2) := by
  filter_upwards [hh.absorb hε (A * p), hh.tendsto_log.eventually_ge_atTop 0]
    with n hn hn'
  change 0 ≤ log (1 / h n) at hn'
  rw [Real.rpow_mul (by positivity)] at hn
  exact hn

variable {L t D r K R Z : ℝ}

private theorem power_volume (hL : 0 < L) (ht : 0 < t) (hD : 0 < D) (K q ε : ℝ) :
    (L * t * D) ^ (3 + ε) * (K * (L * t)⁻¹ ^ 3 * D ^ q) =
      L ^ ε * (K * (t ^ ε * D ^ (q + (3 + ε)))) := by
  rw [Real.mul_rpow (by positivity) hD.le, Real.mul_rpow hL.le ht.le,
    Real.rpow_add hL, Real.rpow_add ht, Real.rpow_add hD q,
    show L ^ (3 : ℝ) = L ^ 3 by norm_cast, show t ^ (3 : ℝ) = t ^ 3 by norm_cast]
  field_simp

/-- Contribution of the initial radius to the power transfer. -/
theorem initial_weight {q : ℝ} (hL : 0 < L) (ht : 0 < t) (hD : 0 < D)
    (hε : 0 < ε) (hK : 0 < K) (hR : 0 < R) (hr : 0 ≤ r)
    (hr' : r ≤ R * (L * t * D)) (hz : Z ≤ K * (L * t)⁻¹ ^ 3 * D ^ q) :
    r ^ (3 + ε) * Z ≤
      L ^ ε * (R ^ (3 + ε) * K * (t ^ ε * D ^ (q + (3 + ε)))) := by
  refine (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hr _)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hr hr' (by positivity : 0 ≤ 3 + ε)) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hR.le (by positivity), mul_assoc, power_volume hL ht hD]
  ring

/-- Contribution of any of the intervening mirrors, with no dependence
on the distance `s` left on the right hand side. -/
theorem mirror_weight {s B q : ℝ} (hL : 0 < L) (ht : 0 < t) (hD : 1 ≤ D)
    (hε : 0 < ε) (hK : 0 < K) (hq : 0 ≤ q) (hs : 0 < s) (hs' : s ≤ L)
    (hB : B ≤ t ^ (3 + ε))
    (hz : Z ≤ K * (L * t)⁻¹ ^ 3 * (B + D ^ q * (L * t * D / s) ^ (3 + ε))) :
    s ^ (3 + ε) * Z ≤ L ^ ε * (2 * K * (t ^ ε * D ^ (q + (3 + ε)))) := by
  let p := 3 + ε
  let W := L * t * D
  have hp : 0 < p := by unfold p; positivity
  have hD' := zero_lt_one.trans_le hD
  have hW : 0 < W := by unfold W; positivity
  have he : s ^ p * B ≤ D ^ q * W ^ p := by
    refine (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hs.le p)).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_nonneg hW.le p)
      (Real.one_le_rpow hD hq))
    rw [← Real.mul_rpow hs.le ht.le]
    exact Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_right hs' ht.le).trans
        (le_mul_of_one_le_right (by positivity) hD)) hp.le
  have he' : s ^ p * (B + D ^ q * (W / s) ^ p) ≤ 2 * (D ^ q * W ^ p) := by
    rw [mul_add, two_mul, mul_left_comm _ (D ^ q), ← Real.mul_rpow hs.le
      (by positivity), mul_div_cancel₀ _ hs.ne']
    exact add_le_add he le_rfl
  refine (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hs.le _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq ?_
  refine Eq.trans ?_ (power_volume hL ht hD' (2 * K) q ε)
  dsimp only [p, W]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
