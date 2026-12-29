module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Improve a bounded estimate by a fresh Gaussian answer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Screen (output)

abbrev Query (Y : Ramp.Panel) := Gaussian.Table (Coord Y) → ℝ

variable {Y : Ramp.Panel} {f : Ω → ℝ} {q r : Query Y}

def adjust (t : ℝ) (q r : Query Y) : Query Y :=
  fun z => min 1 (max (-1) (q z + t * r z))

def score (X : ℝ) (Y : Ramp.Panel) (f : Ω → ℝ) (q : Query Y) (σ : Ω) :=
  2 * f σ * output X Y q σ - output X Y (fun z => q z * q z) σ

theorem adjust_test (t : ℝ) (hq : Test q 1) (hr : Test r 1) :
    Test (adjust t q r) 1 := by
  refine ⟨measurable_const.min (measurable_const.max
    (hq.1.add (measurable_const.mul hr.1))), fun z => abs_le.mpr ?_⟩
  exact ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

theorem square_test {E : Type} [MeasurableSpace E] {a : E → ℝ} (ha : Test a 1) :
    Test (fun z => a z * a z) 1 := by
  simpa only [one_mul] using ha.mul ha

theorem score_integrable (μ : ProbabilityMeasure Ω) (X : ℝ) (hf : Test f 1) (hq : Test q 1) :
    Integrable (score X Y f q) μ.toMeasure := by
  unfold score
  simpa only [mul_assoc] using
    (((hf.mul (Screen.test X hq)).integrable μ.toMeasure).const_mul 2).sub'
      ((Screen.test X (square_test hq)).integrable μ.toMeasure)

theorem score_le (X : ℝ) (hf : Test f 1) (hq : Test q 1) (σ : Ω) :
    score X Y f q σ ≤ 1 := by
  let w : Query Y := fun z => q (z + vector X Y σ)
  have hw : Test w 1 := hq.comp (measurable_id.add measurable_const)
  let P := Gaussian.law (Coord Y)
  have hu := (hw.integrable P).const_mul (2 * f σ)
  have hv := (square_test hw).integrable P
  unfold score output Gaussian.smooth
  rw [← integral_const_mul, ← integral_sub hu hv]
  refine (integral_mono (hu.sub' hv) (integrable_const (1 : ℝ)) fun z => ?_).trans_eq ?_
  · change 2 * f σ * w z - w z * w z ≤ 1
    nlinarith only [sq_nonneg (f σ - w z), abs_le.mp (hf.2 σ)]
  · simp

private theorem raise {a b : ℝ} (ha : |a| ≤ 1) :
    2*a*b - b*b ≤ 2*a*min 1 (max (-1) b) - min 1 (max (-1) b) * min 1 (max (-1) b) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  rcases le_total b (-1) with h|h
  · rw [max_eq_left h, min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    nlinarith only [sq_nonneg (b+1), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  rw [max_eq_right h]
  rcases le_total b 1 with h'|h'
  · rw [min_eq_right h']
  rw [min_eq_left h']
  nlinarith only [sq_nonneg (b-1), mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h')]

private theorem increase {a b c : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1) (t : ℝ) :
    2*a*b - b*b + 2*t*(a*c - b*c) - t^2 ≤
      2*a*min 1 (max (-1) (b+t*c)) -
        min 1 (max (-1) (b+t*c)) * min 1 (max (-1) (b+t*c)) := by
  refine le_trans ?_ (raise (b := b+t*c) ha)
  have hv : c * c ≤ 1 := by nlinarith only [abs_le.mp hc]
  nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]

theorem score_adjust (X t : ℝ) (hf : Test f 1) (hq : Test q 1) (hr : Test r 1) (σ : Ω) :
    score X Y f q σ + 2*t*(f σ * output X Y r σ - output X Y (fun z => q z * r z) σ) - t^2 ≤
      score X Y f (adjust t q r) σ := by
  let v := vector X Y σ
  let P := Gaussian.law (Coord Y)
  have hq' : Test (fun z => q (z+v)) 1 := hq.comp (measurable_id.add measurable_const)
  have hr' : Test (fun z => r (z+v)) 1 := hr.comp (measurable_id.add measurable_const)
  have hs' : Test (fun z => adjust t q r (z+v)) 1 :=
    (adjust_test t hq hr).comp (measurable_id.add measurable_const)
  have hu := ((hq'.integrable P).const_mul (2*f σ)).sub' ((square_test hq').integrable P)
  have hv := (((hr'.integrable P).const_mul (f σ)).sub' ((hq'.mul hr').integrable P)).const_mul (2*t)
  have hw := ((hs'.integrable P).const_mul (2*f σ)).sub' ((square_test hs').integrable P)
  have he := integral_mono ((hu.add hv).sub' (integrable_const (t^2))) hw
    (fun z => increase (b := q (z+v)) (hf.2 σ) (hr'.2 z) t)
  rw [integral_sub (hu.add hv) (integrable_const _)] at he
  simp only [Pi.add_apply] at he
  rw [integral_add hu hv, integral_const,
    probReal_univ,one_smul, integral_const_mul (2*t), integral_sub
      ((hr'.integrable P).const_mul (f σ)) ((hq'.mul hr').integrable P),
    integral_sub ((hq'.integrable P).const_mul (2*f σ)) ((square_test hq').integrable P),
    integral_sub ((hs'.integrable P).const_mul (2*f σ)) ((square_test hs').integrable P)] at he
  simp only [integral_const_mul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
