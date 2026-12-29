module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Geometry
public import UniqueCFT.Entropy.Inner.Polygon.Radial

/-! Integrated horizontal variation on the physical interval of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M w r t x D : ℝ}


open Leakage (edge labels)

def change (S : Finset Sweep.Site → ℝ) (n : ℕ) (w t : ℝ) :=
  polygonCost S n (radius n w (1/12) (exp t)) (exp t) -
    polygonCost S n (radius n w (1/16) (exp t)) (exp t)

theorem change_eq (S : Finset Sweep.Site → ℝ) (n : ℕ) (w t : ℝ) :
    change S n w t = labelCost S n w (exp t) (1/12) - labelCost S n w (exp t) (1/16) -
      (1/12 - 1/16) * (n * sideSpeed n w (exp t) * stripCeiling S) := by
  have he := congrArg (fun a : ℝ => n * a * stripCeiling S)
    (side_affine n w (exp t) (1/16) (1/12))
  unfold change polygonCost labelCost
  linarith only [he]

theorem point (hs : StripEntropy S M) (hD : ∀ t, Tube.reading S t ∈ Icc 0 D)
    (hn : 2 ≤ n) (hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w) (hx : x ∈ labels)
    (hd : DifferentiableAt ℝ (labelCost S n w (exp t)) x) :
    n*w*sideFactor n * edge S n w t x ≤
      deriv (labelCost S n w (exp t)) x -
        n * sideSpeed n w (exp t) * stripCeiling S + sideFactor n * (16*D) := by
  have hr := exp_pos t
  have hq := Leakage.label_radius hw hnw hr hx
  have hη : UniqueCFT.Geometry.Crown.cut n ∈ Icc 0 (turn n) := by
    rw [UniqueCFT.Geometry.Crown.cut,turn]
    exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith only [pi_pos])
      (Nat.cast_nonneg n)⟩
  have he := edgeCost_le_sideDerivative hs hn hr hq hη
  have hp := (show 0 < w*exp t/16 by positivity).trans_le
    (Leakage.extent_bounds hn hw hnw hx).1
  have hi := initial_le hs hn hw hr hp hd
  have hf := (by norm_num : (0:ℝ) ≤ 3).trans (sideFactor_bounds hn).1
  have hg := mul_le_mul_of_nonneg_left (gap_le hD hr hx hq) hf
  have hh := mul_le_mul_of_nonneg_left he (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg n) hw.le) hf)
  unfold edge Leakage.body Leakage.extent
  unfold sideDerivative at hh
  unfold sideSpeed at hi ⊢
  linarith only [hg,hi,hh]

theorem endpoint (hs : StripEntropy S M) (hD : ∀ t, Tube.reading S t ∈ Icc 0 D)
    (hn : 2 ≤ n) (hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w)
    (hi : IntegrableOn (edge S n w t) labels) :
    n*w * (∫ x in labels, edge S n w t x) ≤ max (change S n w t) 0 + D := by
  let F := labelCost S n w (exp t)
  let B := (n:ℝ) * sideSpeed n w (exp t) * stripCeiling S
  have hord : (1/16 : ℝ) ≤ 1/12 := by norm_num
  have hF : AbsolutelyContinuousOnInterval F (1/16) (1/12) :=
    regular hs hn hw (exp_pos _) (fun _ hx => Leakage.extent_bounds hn hw hnw hx)
  have hd : ∀ᵐ x ∂volume.restrict labels, DifferentiableAt ℝ F x := by
    rw [Leakage.labels,ae_restrict_iff' measurableSet_Icc]
    simpa only [uIcc_of_le hord] using hF.ae_differentiableAt
  have hj : IntegrableOn (deriv F) labels :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hord).mp hF.intervalIntegrable_deriv
  have hb : IntegrableOn (fun _ => B) labels := integrableOn_const measure_Icc_lt_top.ne
  have hc : IntegrableOn (fun _ => sideFactor n * (16*D)) labels :=
    integrableOn_const measure_Icc_lt_top.ne
  have hh : ∀ᵐ x ∂volume.restrict labels, n*w*sideFactor n * edge S n w t x ≤
      deriv F x - B + sideFactor n * (16*D) := by
    filter_upwards [hd,ae_restrict_mem (show MeasurableSet labels from measurableSet_Icc)]
      with x hx hu
    exact point hs hD hn hw hnw hu hx
  have hu := integral_mono_ae (hi.const_mul _) ((hj.sub hb).add hc) hh
  rw [integral_const_mul,integral_add' (hj.sub hb) hc,integral_sub' hj hb,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hu
  have he : (∫ x in labels, deriv F x) = F (1/12) - F (1/16) := by
    rw [Leakage.labels,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hord]
    exact hF.integral_deriv_eq_sub
  have hq : change S n w t = F (1/12) - F (1/16) - (1/12-1/16)*B := change_eq _ _ _ _
  have hv : volume.real labels = 1/12 - 1/16 := by
    rw [Leakage.labels,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hord)]
  rw [hv,he] at hu
  have hf := (sideFactor_bounds hn).1
  have hD' := (hD 0).1.trans (hD 0).2
  apply le_of_mul_le_mul_left _ (show 0 < sideFactor n by linarith only [hf])
  have hmax := le_max_right (change S n w t) 0
  linarith only [hq,hu,mul_le_mul_of_nonneg_right hf hmax,
    le_max_left (change S n w t) 0,hmax,mul_nonneg (by linarith only [hf] : 0 ≤ sideFactor n) hD']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
