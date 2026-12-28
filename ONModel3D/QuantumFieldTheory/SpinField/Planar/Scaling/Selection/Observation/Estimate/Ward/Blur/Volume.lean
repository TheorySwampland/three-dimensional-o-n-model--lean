module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Smooth

/-! # The volume cost of three box differences at the smoothing scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Equator.Peak.Wall (terminal)

variable {u K : ℝ}

theorem ratio_bound (hu : 0 < u) (hM : 0 < M) (hm : a.val * M ≤ 40 / u^2)
    (hr : u^3 / 4 < a.val * r) :
    ((box (M+3)).card : ℝ) * (12 / (2*(r:ℝ)+1))^3 ≤ (9*40*48:ℝ)^3 / u^15 := by
  have hv : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have ha : 0 < a.val := a.property
  have hm' := (le_div_iff₀ (by positivity : 0 < u^2)).mp hm
  have hr' : (r:ℝ) * (9*40*48) * a.val ≥ (9*40*12) * u^3 := by linarith only [hr]
  have h₁ : (2*((M:ℝ)+3)+1) * 12 ≤ (9 * M) * 12 := by linarith only [hv]
  have h₂ : (9 * (M:ℝ)) * 12 * u^5 ≤ 9 * 40 * 48 * (2*(r:ℝ)+1) := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hr',mul_le_mul_of_nonneg_right hm' (pow_pos hu 3).le,
      mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) r),ha]
  rw [box_card]
  push_cast
  rw [← mul_pow,show u^15=(u^5)^3 by ring,← div_pow]
  apply pow_le_pow_left₀ (by positivity) _ 3
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans h₂

theorem amplitude_bound (ht : 0 ≤ t) (hm : (spacing t).val * M ≤ 40 / u^2) :
    3 * (spacing t).val * (M:ℝ)^2 ≤ 6 * 40^2 * (terminal t:ℝ) / u^4 := by
  have ha : 0 < (spacing t).val := (spacing t).property
  have hb : ((spacing t).val)⁻¹ ≤ 2 * (terminal t:ℝ) := by
    change (Real.exp (-t))⁻¹ ≤ 2 * (terminal t:ℝ)
    rw [Real.exp_neg,inv_inv]
    have he : Real.exp t / 2 < terminal t := Nat.div_two_lt_floor
      (Real.one_le_exp_iff.mpr ht)
    linarith only [he]
  calc
    _ = 3 * (spacing t).val⁻¹ * ((spacing t).val * (M:ℝ))^2 := by field_simp
    _ ≤ 3 * (2 * (terminal t:ℝ)) * (40 / u^2)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num))
        (pow_le_pow_left₀ (by positivity) hm 2) (by positivity) (by positivity)
    _ = _ := by ring

def factor (K : ℝ) := K * (9*40*48:ℝ)^3 * (6*40^2)

theorem volume (hK : 0 ≤ K) (ht : 0 ≤ t) (p : Sizes (spacing t) (error ξ t ^ σ) h m)
    (hr : (error ξ t ^ σ)^3 / 4 < (spacing t).val * r) :
    let M := horizon (spacing t) (error ξ t ^ σ)
    K * (box (M+3)).card * (12/(2*(r:ℝ)+1))^3 * (3 * (spacing t).val * (M:ℝ)^2) ≤
      factor K * error ξ t ^ (-(σ * 19)) * terminal t := by
  intro M
  have hi := ratio_bound p.positive p.pos p.horizon_bounds.2 hr
  have ha := amplitude_bound ht p.horizon_bounds.2
  have he := Speed.error_pos ξ t
  have hu := p.positive
  have hp : 0 < (spacing t).val := (spacing t).property
  rw [mul_assoc K]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hi hK) ha (by positivity)
    (by positivity)).trans_eq ?_
  rw [factor,Real.rpow_neg he.le,Real.rpow_mul he.le,Real.rpow_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
