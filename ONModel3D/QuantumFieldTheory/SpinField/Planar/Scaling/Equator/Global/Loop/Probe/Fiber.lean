module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Distribution
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Real.Pi.Bounds

/-! At fixed polar angle the map from latitude width to the
radius ratio decreases with speed at least one. This controls the
projected test on arbitrary measurable sets of ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open Ratio (radius)
open scoped ENNReal

def horizontal := Ioo (π/2-1/50) (π/2+1/50)
def vertical := Ioo (49/100:ℝ) (52/100)

variable {x y : ℝ} {A : Set ℝ}

theorem sine_large (hx : x ∈ horizontal) : 9/10 ≤ sin x := by
  have hz := (abs_le.mp (abs_sin_sub_sin_le x (π/2))).1
  rw [sin_pi_div_two] at hz
  have hb : |x-π/2| ≤ 1/50 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  linarith only [hz,hb]

theorem sine_pos (hy : y ∈ vertical) : 0 < sin y :=
  sin_pos_of_pos_of_lt_pi (by linarith only [hy.1]) (by linarith only [hy.2,pi_gt_three])

theorem derivative (hy : y ∈ vertical) (x : ℝ) :
    HasDerivAt (fun v => radius (x,v)) (-(sin x * cos y / (sin y)^2)) y := by
  have hd := ((hasDerivAt_const y (sin x)).div (hasDerivAt_sin y) (sine_pos hy).ne').sub_const 1
  simpa only [radius,Pi.div_apply,zero_mul,zero_sub,neg_div] using hd

theorem steep (hx : x ∈ horizontal) (hy : y ∈ vertical) :
    1 ≤ sin x * cos y / (sin y)^2 := by
  have hu : 0 < y := by linarith only [hy.1]
  have hv : y ≤ 3/5 := by linarith only [hy.2]
  have hc : 4/5 ≤ cos y := by
    linarith only [one_sub_sq_div_two_le_cos (x := y),pow_le_pow_left₀ hu.le hv 2]
  rw [one_le_div (pow_pos (sine_pos hy) 2)]
  have hm := mul_le_mul (sine_large hx) hc (by norm_num) (by linarith only [sine_large hx])
  linarith only [hm,pow_le_pow_left₀ (sine_pos hy).le ((sin_le hu.le).trans hv) 2]

theorem anti_vertical (hx : x ∈ horizontal) :
    AntitoneOn (fun u => radius (x,u)) vertical := by
  intro y hy z hz hyz
  have he := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hy.1,pi_pos]) (by linarith only [hz.2,pi_gt_three]) hyz
  exact sub_le_sub (div_le_div_of_nonneg_left
    (by linarith only [sine_large hx] : 0 ≤ sin x) (sine_pos hy) he) le_rfl

theorem fiber {D : Set ℝ} (hx : x ∈ horizontal) (hd : MeasurableSet D)
    (hv : D ⊆ vertical) (hi : MapsTo (fun u => radius (x,u)) D A) :
    volume D ≤ volume A := by
  let f' (y : ℝ) := -(sin x * cos y / (sin y)^2)
  have he := lintegral_deriv_eq_volume_image_of_antitoneOn (f' := f') hd
    (fun y hy => (derivative (hv hy) x).hasDerivWithinAt) ((anti_vertical hx).mono hv)
  apply le_trans _ (measure_mono (image_subset_iff.mpr hi))
  rw [← he,← setLIntegral_one]
  refine setLIntegral_mono' hd fun y hy => ?_
  dsimp only [f']
  rw [neg_neg,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (steep hx (hv hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
