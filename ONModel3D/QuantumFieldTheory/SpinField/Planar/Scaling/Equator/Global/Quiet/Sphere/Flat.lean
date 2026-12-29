module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The uncut stereographic density has the volume of the unit three-sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Filter MeasureTheory Set Metric Real
open QFTInfra.Foundation (Point)
open scoped Topology

private def correction (t : ℝ) : ℝ := t*(t^2-1)/(1+t^2)^2

private theorem derivative (t : ℝ) :
    HasDerivAt (fun u => arctan u + correction u) (8*t^2/(1+t^2)^3) t := by
  have ht : (1+t^2 : ℝ) ≠ 0 := by positivity
  have hsq := (hasDerivAt_id' t).pow 2
  have hnum := (hasDerivAt_id' t).mul (hsq.sub_const 1)
  have hden := (hsq.const_add 1).pow 2
  have h := (hasDerivAt_arctan t).add (hnum.div hden (pow_ne_zero 2 ht))
  convert h using 1
  · rfl
  · norm_num only [Pi.pow_apply,Pi.mul_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one,one_mul,mul_one]
    field_simp [ht]
    ring

private theorem correction_limit : Tendsto correction atTop (𝓝 0) := by
  let f (y : ℝ) := y*(1-y^2)/(1+y^2)^2
  have hf : ContinuousAt f 0 :=
    (continuous_id.mul (continuous_const.sub (continuous_id.pow 2))).continuousAt.div
      ((continuous_const.add (continuous_id.pow 2)).pow 2).continuousAt (by norm_num)
  have h := hf.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have he : (fun t : ℝ => f t⁻¹) =ᶠ[atTop] correction := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hq : (1+(t^2)⁻¹ : ℝ) ≠ 0 := by positivity
    dsimp only [f,correction]
    rw [inv_pow]
    field_simp [ht.ne',hq]
    ring
  simpa only [f,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_div] using h.congr' he

private theorem radial_integral :
    (∫ r in Ioi (0:ℝ), r^2/(1+r^2/4)^3) = π/2 := by
  let f (r : ℝ) := arctan (r/2) + correction (r/2)
  have hd (r : ℝ) : HasDerivAt f (r^2/(1+r^2/4)^3) r := by
    have h := (derivative (r/2)).comp r ((hasDerivAt_id' r).div_const 2)
    convert h using 1
    · rfl
    · have he : (1+r^2/4 : ℝ) = 1+(r/2)^2 := by ring
      rw [he]
      ring
  have ht : Tendsto (fun r : ℝ => r/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hc : Tendsto (fun u : ℝ => arctan u + correction u) atTop (𝓝 (π/2)) := by
    simpa only [add_zero] using
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).add correction_limit
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun r _ => hd r) (fun r _ => by positivity) (hc.comp ht)
  simpa [f,correction] using h

theorem weight_volume : (∫ x : Point 2, weight 3 x) = 2*π^2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let f (r : ℝ) := ((1+r^2/4) : ℝ)^(-(3:ℝ))
  have hvol : (volume : Measure E).real (ball (0:E) 1) = π*4/3 := by
    change (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) = _
    rw [Measure.real_def,EuclideanSpace.volume_ball_fin_three]
    norm_num [ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity)]
  have hradial (r : ℝ) : r^2 • f r = r^2/(1+r^2/4)^3 := by
    have hpow : ((1+r^2/4) : ℝ)^(3:ℝ) = ((1+r^2/4) : ℝ)^3 :=
      rpow_natCast _ 3
    rw [smul_eq_mul]
    dsimp only [f]
    rw [rpow_neg (by positivity),hpow]
    exact (div_eq_mul_inv _ _).symm
  have hdim : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hnorm (x : Point 2) :
      ‖(WithLp.toLp 2 x : E)‖ = Critical.Interaction.radius x := by
    rw [EuclideanSpace.norm_eq, Critical.Interaction.radius]
    simp only [Real.norm_eq_abs, sq_abs]
  calc
    (∫ x : Point 2, weight 3 x) = ∫ x : E, f ‖x‖ := by
      rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
        (MeasurableEquiv.toLp 2 (Point 2)).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change weight 3 x = f ‖(WithLp.toLp 2 x : E)‖
      rw [hnorm]
      rfl
    _ = (3:ℕ) • (π*4/3) • ∫ r in Ioi (0:ℝ), r^2 • f r := by
      simpa only [hdim, hvol, Nat.reduceSub] using
        integral_fun_norm_addHaar (volume : Measure E) f
    _ = 2*π^2 := by
      simp only [hradial, radial_integral, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
