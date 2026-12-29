module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Continuity

/-! Strict short-distance growth and spectral order dominate the spatially smeared heated covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Critical.Rotation (Plane)
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ} {f g : Plane → ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hline : Strict (line Q) η)

include hS hg hη hc hQ in
private theorem continuous_line : ContinuousOn (line Q) (Ioi 0) := by
  refine ((continuous hS hg hη hc hQ).div_const 2).congr fun r hr => ?_
  change line Q r = profile Q r / 2
  rw [component Q hr, mul_div_cancel_left₀ _ two_ne_zero]

include hS hg hη hc hC hQ hline in
private theorem line_bound : ∃ B ≥ (0 : ℝ), ∀ r > 0, line Q r ≤ B * (1 + r ^ (-(3/2) : ℝ)) := by
  obtain ⟨d,D,_,hD,hgrowth⟩ := hline.growth
  let B := max D 1 * line Q 1
  have hL := hline.positive 1 one_pos
  have hB : 0 ≤ B := mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hL.le
  refine ⟨B,hB,fun r hr => ?_⟩
  by_cases hsmall : r ≤ 1
  · have hp := Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr hsmall)
      (sub_le_self (3/2 : ℝ) hη.le)
    have hpow : (1/r) ^ (3/2 : ℝ) = r ^ (-(3/2) : ℝ) := by
      rw [one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le]
    calc
      line Q r ≤ D * (1/r) ^ (3/2-η) * line Q 1 := (hgrowth r 1 hr hsmall).2
      _ ≤ D * r ^ (-(3/2) : ℝ) * line Q 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hp.trans_eq hpow) hD.le) hL.le
      _ = (D * line Q 1) * r ^ (-(3/2) : ℝ) := by ring
      _ ≤ B * r ^ (-(3/2) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le)
          (Real.rpow_nonneg hr.le _)
      _ ≤ B * (1 + r ^ (-(3/2) : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB
  · calc
      line Q r ≤ line Q 1 := (order hS hg hη hc hC hQ one_pos (le_of_not_ge hsmall)).2
      _ ≤ B := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_right D 1) hL.le
      _ ≤ B * (1 + r ^ (-(3/2) : ℝ)) :=
        le_mul_of_one_le_right hB (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _))

include hS hg hη hc hQ in
private theorem plane_slice_measurable (hf : Continuous f) (hg' : Continuous g) (u v : ℝ) :
    AEStronglyMeasurable (fun z : Plane × Plane => Transfer.sliceKernel Q u v z * f z.1 * g z.2) volume := by
  classical
  let D : Set (Plane × Plane) := {z | z.1 ≠ z.2}
  have hR : Continuous (Transfer.sliceRadius u v) := Collision.radius_continuous.comp
    ((Reading.event.symm.continuous.comp (continuous_const.prodMk continuous_fst)).sub
      (Reading.event.symm.continuous.comp (continuous_const.prodMk continuous_snd)))
  have hL : ContinuousOn (fun z => line Q (Transfer.sliceRadius u v z)) D :=
    (continuous_line hS hg hη hc hQ).comp hR.continuousOn fun _ hz =>
      Collision.radius_pos (sub_ne_zero.mpr (Transfer.slice_separated u v hz))
  have hD : MeasurableSet D := (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  have hk : AEStronglyMeasurable (Transfer.sliceKernel Q u v) volume := by
    refine (hL.measurable_piecewise (continuousOn_const (c := (0:ℝ))) hD).aestronglyMeasurable.congr ?_
    filter_upwards [Transfer.plane_ae_ne] with z hz
    rw [Set.piecewise,ite_eq_left (show z ∈ D from hz)]
    exact (radial hS hQ (Transfer.slice_separated u v hz)).symm
  exact (hk.mul (hf.comp continuous_fst).aestronglyMeasurable).mul
    (hg'.comp continuous_snd).aestronglyMeasurable

include hS hg hη hc hC hQ hline in
private theorem plane_envelope (hf : Continuous f) (hg' : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) :
    ∃ D : Plane × Plane → ℝ, Integrable D ∧ ∀ u v : ℝ,
      ∀ᵐ z : Plane × Plane, ‖Transfer.sliceKernel Q u v z * f z.1 * g z.2‖ ≤ D z := by
  obtain ⟨B,hB,hlineB⟩ := line_bound hS hg hη hc hC hQ hline
  refine ⟨fun z => B * (|f z.1| * |g z.2| + ‖z.1-z.2‖ ^ (-(3/2) : ℝ) * |f z.1| * |g z.2|),?_,?_⟩
  · have hp : Integrable (fun z : Plane × Plane => |f z.1| * |g z.2|) := by
      rw [Measure.volume_eq_prod]
      exact ((hf.integrable_of_hasCompactSupport hfK).abs).mul_prod
        ((hg'.integrable_of_hasCompactSupport hgK).abs)
    exact (hp.add (Transfer.plane_weighted_integrable (by norm_num : (3/2 : ℝ) < 2)
      hf hg' hfK hgK)).const_mul B
  intro u v
  filter_upwards [Transfer.plane_ae_ne] with z hz
  have hd := Transfer.norm_sub_le_event_radius u v z.1 z.2
  have hp : 0 < ‖z.1-z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hr : 0 < Transfer.sliceRadius u v z := hp.trans_le hd
  have hk : Transfer.sliceKernel Q u v z = line Q (Transfer.sliceRadius u v z) :=
    radial hS hQ (Transfer.slice_separated u v hz)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,hk,abs_of_pos (hline.positive _ hr)]
  have hdec := Real.rpow_le_rpow_of_nonpos hp hd (by norm_num : -(3/2 : ℝ) ≤ 0)
  calc
    _ ≤ (B * (1 + ‖z.1-z.2‖ ^ (-(3/2) : ℝ))) * |f z.1| * |g z.2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hlineB _ hr).trans (mul_le_mul_of_nonneg_left (add_le_add_right hdec 1) hB))
        (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

include hS hg hη hc hC hQ hline in
theorem planePair_integrable (hf : Continuous f) (hg' : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) (u v : ℝ) :
    Integrable (fun z : Plane × Plane => Equator.Magnetic.kernel Q 2 ![0,0]
      ![Reading.event.symm (u,z.1),Reading.event.symm (v,z.2)] * f z.1 * g z.2) := by
  obtain ⟨D,hD,hbound⟩ := plane_envelope hS hg hη hc hC hQ hline hf hg' hfK hgK
  exact hD.mono' (plane_slice_measurable hS hg hη hc hQ hf hg' u v) (hbound u v)

include hS hg hη hc hC hQ hline in
theorem planePair_continuous (hf : Continuous f) (hg' : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) : Continuous (Transfer.planePair Q f g) := by
  obtain ⟨D,hD,hbound⟩ := plane_envelope hS hg hη hc hC hQ hline hf hg' hfK hgK
  apply continuous_iff_continuousAt.mpr
  intro s
  refine tendsto_integral_filter_of_dominated_convergence D
    (Eventually.of_forall (plane_slice_measurable hS hg hη hc hQ hf hg' 0))
    (Eventually.of_forall (hbound 0)) hD ?_
  filter_upwards [Transfer.plane_ae_ne] with z hz
  have hR : Continuous (fun t => Transfer.sliceRadius 0 t z) := Collision.radius_continuous.comp
    (continuous_const.sub (Reading.event.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hL : Continuous (fun t => line Q (Transfer.sliceRadius 0 t z)) :=
    (continuous_line hS hg hη hc hQ).comp_continuous hR fun t =>
      Collision.radius_pos (sub_ne_zero.mpr (Transfer.slice_separated 0 t hz))
  have he (t : ℝ) : Transfer.sliceKernel Q 0 t z = line Q (Transfer.sliceRadius 0 t z) :=
    radial hS hQ (Transfer.slice_separated 0 t hz)
  change Tendsto (fun t => Transfer.sliceKernel Q 0 t z * f z.1 * g z.2) (𝓝 s)
    (𝓝 (Transfer.sliceKernel Q 0 s z * f z.1 * g z.2))
  simp only [he]
  exact ((hL.mul continuous_const).mul continuous_const).continuousAt

include hS hg hη hc hC hQ hline in
theorem planePair_slab_limit (hf : Continuous f) (hg' : Continuous g)
    (hfK : HasCompactSupport f) (hgK : HasCompactSupport g) (s : ℝ) :
    Tendsto (fun nm : ℕ × ℕ => ∫ z : ℝ × ℝ,
      Equator.Rigid.Special.Axis.Margin.slabTime nm.1 z.1 *
        Equator.Rigid.Special.Axis.Margin.slabTime nm.2 z.2 * Transfer.planePair Q f g (s+z.2-z.1))
      atTop (𝓝 (Transfer.planePair Q f g s)) :=
  Transfer.slab_average_tendsto (planePair_continuous hS hg hη hc hC hQ hline hf hg' hfK hgK) s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
