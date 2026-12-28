module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Change.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-!
# A prediction measured at a positive physical radius

The physical radius may be rounded independently of the inverse spacing.
Slow variation removes their relative change of units. A separate Potter
estimate controls a growing template of vanishing physical width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Scaling Construction

variable {a : ℕ → Spacing} {p : ℕ → ℕ} {ρ : ℝ}

/-- A positive limiting physical radius requires diverging lattice radius. -/
theorem tendsto_radius_steps (ha : Vanishing a) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto p atTop atTop := by
  have ht : Tendsto (fun k => (a k).val) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, .of_forall fun k => (a k).property⟩
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact ((tendsto_inv_nhdsGT_zero.comp ht).atTop_mul_pos hρ hp).congr
    fun k => inv_mul_cancel_left₀ (a k).property.ne' _

theorem tendsto_width_div_radius {R : ℕ → ℕ+}
    (hR : Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 0)) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => ((R k).val : ℝ) / (p k : ℝ)) atTop (𝓝 0) := by
  have hd := hR.div hp hρ.ne'
  rw [zero_div] at hd
  exact hd.congr fun k => mul_div_mul_left _ _ (a k).property.ne'

/-- A slow factor has the same asymptotic value at the two macroscopic scales. -/
theorem Slow.tendsto_radius_ratio {w : ℕ → ℝ} (hs : Slow w) (ha : Vanishing a)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => w (p k) / w (resolution (a k))) atTop (𝓝 1) := by
  have hratio : Tendsto (fun k => (p k : ℝ) / (resolution (a k) : ℝ)) atTop (𝓝 ρ) := by
    have hd := hp.div (tendsto_resolution_product ha) one_ne_zero
    rw [div_one] at hd
    exact hd.congr fun k => mul_div_mul_left _ _ (a k).property.ne'
  exact tendsto_slow_ratio hs (tendsto_resolution ha) hρ hratio

/-- A positive power of the width ratio absorbs the change in the measured
factor. The divergence of the lattice width need not have a prescribed rate. -/
theorem Slow.tendsto_weighted_width {w : ℕ → ℝ} (hs : Slow w) (hw : ∀ n, 0 < w n)
    {R : ℕ → ℕ+} (hR : Tendsto R atTop atTop) (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun k => ((R k).val : ℝ) / (p k : ℝ)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => w (R k).val / w (p k) * (((R k).val : ℝ) / p k) ^ η)
      atTop (𝓝 0) := by
  let e := η / 2
  have he : 0 < e := half_pos hη
  have hg := (hr.rpow_const (Or.inr he.le)).const_mul ((2 : ℝ) ^ e)
  rw [Real.zero_rpow he.ne', mul_zero] at hg
  refine squeeze_zero' (.of_forall fun k => by
    have := hw (R k).val
    have := hw (p k)
    positivity) ?_ hg
  filter_upwards [(tendsto_PNat_val_atTop_atTop.comp hR).eventually (hs.potter_lower hw he),
    hp.eventually (eventually_gt_atTop 0), hr.eventually_lt_const zero_lt_one]
    with k hpot hpk hle
  have hp' : (0 : ℝ) < p k := by exact_mod_cast hpk
  have hR' : (0 : ℝ) < (R k).val := by exact_mod_cast (R k).pos
  have hle' : (R k).val ≤ p k := by exact_mod_cast ((div_lt_one hp').mp hle).le
  have hq : w (R k).val / w (p k) * (((R k).val : ℝ) / p k) ^ e ≤ 2 ^ e := by
    have hpw := hw (p k)
    rw [Real.div_rpow (by positivity) (by positivity), div_mul_div_comm,
      div_le_iff₀ (by positivity)]
    exact hpot (p k) hle'
  rw [show η = e + e by unfold e; ring, Real.rpow_add (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part}

/-- The measured prefactor seen at a radius tending to `ρ` in physical units. -/
theorem tendsto_multiplier_radius (h : Calibrated ν Δ B z D) (c : Part)
    (ha : Vanishing a) (hρ : 0 < ρ)
    (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => |multiplier D (a k) c| * D.factor c (p k) / (p k : ℝ) ^ 3)
      atTop (𝓝 (1 / ρ ^ 3)) := by
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨hw, _, hs, _⟩ := hcal c
  refine ((hs.tendsto_radius_ratio ha hρ hp).div (hp.pow 3) (by positivity)).congr ?_
  intro k
  dsimp only [multiplier, Pi.div_apply]
  have ha' : 0 < (a k).val := (a k).property
  rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (hw _), mul_pow,
    inv_pow, div_eq_mul_inv]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Transfer a vanishing prediction error from integer units to the physical insertion. -/
theorem tendsto_prediction_multiplier (h : Calibrated ν Δ B z D) (ha : Vanishing a)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ))
    {X : ℕ → Observable} (hX : Tendsto
      (fun k => (p k : ℝ) ^ 3 * prediction (X k) (p k) / D.factor c (p k))
      atTop (𝓝 0)) :
    Tendsto (fun k => prediction (multiplier D (a k) c • X k) (p k)) atTop (𝓝 0) := by
  have hh := (h.tendsto_multiplier_radius c ha hρ hp).mul hX
  rw [mul_zero] at hh
  obtain ⟨_, _, hcal⟩ := h
  refine hh.congr' ?_
  filter_upwards [(tendsto_radius_steps ha hρ hp).eventually (eventually_gt_atTop 0)] with k hk
  have hw := (hcal c).1 (p k)
  rw [prediction_smul]
  field_simp

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
