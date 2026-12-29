module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Mass
import Mathlib.Tactic.Linarith

/-! A fixed outer window reads the floor projection on its entire
energy band. Testing against the atom itself bounds the coefficient
by the norm of the centered charge divided by the atom norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace

open Stress.Insertion Stress.Insertion.Radial Stress.Geometry
open Dose.Leg (Magnetic)
open Correlation
open Channel (ground)

variable {K : Kernel 2} {Δ e a : ℝ} {h : Dose.Leg.Geometry K Δ}

def window (K : Kernel 2) (Δ : ℝ) (x : Magnetic K Δ) :=
  ∫ u : Plane, density Correlation.outer u *
    (Infrared.Pair.prefactor Δ u * ⟪x,charge K Δ (inverted u)⟫_ℝ)

def weight (Δ e : ℝ) (u : Plane) :=
  density Correlation.outer u * (Infrared.Pair.prefactor Δ u * coupling Δ e (inverted u))

private theorem far {u : Plane} (hd : 0 ≤ Δ) (hu : density Correlation.outer u ≠ 0) :
    Small (inverted u) ∧ 0 < Infrared.Pair.prefactor Δ u ∧ Infrared.Pair.prefactor Δ u ≤ 1 := by
  obtain ⟨v,hv⟩ := windows.inner.positive
  have hs : Shell u v := windows.shell (u,v) (mul_ne_zero hu hv.ne')
  have hp := price_pos Δ hs
  refine ⟨hs.outer,pos_of_mul_pos_right hp (Real.rpow_pos_of_pos zero_lt_two _).le,?_⟩
  rw [Infrared.Pair.prefactor,Fin.prod_univ_two]
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (hs.far 0) (by positivity))
      (Real.one_le_rpow (hs.far 1) (by positivity)))

private theorem weight_eq (hl : Level h e a) {x : Magnetic K Δ}
    (hx : x ∈ Radial.Band (magneticExtension K) Δ e) (u : Plane) :
    density Correlation.outer u * (Infrared.Pair.prefactor Δ u * ⟪x,charge K Δ (inverted u)⟫_ℝ) =
      ⟪x,ground h e⟫_ℝ * weight Δ e u := by
  by_cases hu : density Correlation.outer u = 0
  · simp [weight,hu]
  have hs := (far hl.low hu).1
  have hm := hl.residual _ hs x (band_mono hl.gap.le hx)
  rw [inner_sub_right,sub_eq_zero,real_inner_smul_right] at hm
  rw [hm,weight]
  ring

private theorem weight_nonneg (hl : Level h e a) (u : Plane) : 0 ≤ weight Δ e u := by
  rcases (windows.outer.nonneg u).eq_or_lt with he|he
  · rw [weight,← he,zero_mul]
  have hh := far hl.low he.ne'
  exact (mul_pos he (mul_pos hh.2.1 (coupling_pos _ _ hh.1))).le

private theorem weight_measurable (Δ e : ℝ) : Measurable (weight Δ e) := by
  have hv : Measurable (inversion : Point 2 → Point 2) := by
    unfold inversion
    exact ((continuous_radius.measurable.pow_const _).inv).smul measurable_id
  have hi : Measurable (fun u : Plane => inverted u) :=
    Measurable.of_eval fun i => hv.comp (measurable_pi_apply i)
  unfold weight density Infrared.Pair.prefactor coupling chord Correlation.offset
  simp only [Fin.prod_univ_two]
  have hr := continuous_radius.measurable
  fun_prop

private theorem weight_integrable (hl : Level h e a) : Integrable (weight Δ e) := by
  let y := ground h e
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hl.nonzero
  have hh : Integrable (fun u => density Correlation.outer u * 6) := windows.outer.integrable.mul_const _
  have hi := hh.div_const ‖y‖
  refine hi.mono' (weight_measurable _ _).aestronglyMeasurable (Eventually.of_forall ?_)
  intro u
  rw [Real.norm_of_nonneg (weight_nonneg hl u)]
  by_cases hu : density Correlation.outer u = 0
  · simp [weight,hu]
  obtain ⟨hs,hp,hq⟩ := far hl.low hu
  have hm := weight_eq hl hl.eigen.band u
  rw [real_inner_self_eq_norm_sq] at hm
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm y (charge K Δ (inverted u)))
  have hb := charge_bound h hl.vacuum hl.wick hl.low hl.high hs
  have ha := hh.trans (mul_le_mul_of_nonneg_left hb hn.le)
  have hd := (mul_le_mul_of_nonneg_left ha hp.le).trans
    (mul_le_of_le_one_left (by positivity) hq)
  change weight Δ e u ≤ density Correlation.outer u * 6 / ‖y‖
  rw [le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ hn
  change _ = ‖y‖^2 * weight Δ e u at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hd (windows.outer.nonneg u)]

theorem window_value (hl : Level h e a) :
    ∃ b > 0, ∀ x ∈ Radial.Band (magneticExtension K) Δ e, window K Δ x = ⟪x,ground h e⟫_ℝ * b := by
  refine ⟨∫ u, weight Δ e u,?_,fun x hx => ?_⟩
  · have he : Function.support (weight Δ e) = Function.support (density Correlation.outer) := by
      ext u
      simp only [Function.mem_support,weight]
      refine ⟨fun hh => (mul_ne_zero_iff.mp hh).1,fun hu => ?_⟩
      have hh := far hl.low hu
      exact mul_ne_zero hu (mul_pos hh.2.1 (coupling_pos _ _ hh.1)).ne'
    rw [gt_iff_lt,integral_pos_iff_support_of_nonneg (weight_nonneg hl) (weight_integrable hl),he]
    let : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin 2 => (volume : Measure (Point 2)))
    obtain ⟨u,hu⟩ := windows.outer.positive
    have hc : Continuous (density Correlation.outer) := by unfold density; fun_prop
    exact (integral_pos_iff_support_of_nonneg windows.outer.nonneg windows.outer.integrable).mp
      (integral_pos_of_integrable_nonneg_ne_zero (x := u) hc windows.outer.integrable
        windows.outer.nonneg hu.ne')
  rw [window,← integral_const_mul]
  exact integral_congr_ae (.of_forall (weight_eq hl hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
