module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The part of the chart beyond the inner radius only sees a
spherical ball with volume of order R³. On its complement the
distance to every active center pays for the full integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded

open QFTInfra.Foundation (Point)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology
open Spherical.Atlas Spherical.Atlas.Gap
open Network.Volume (balls dist_center unitVolume unitVolume_pos)

variable {ι : Type} [Fintype ι] [Nonempty ι] {p : ι → Spherical.Atlas.Space} {a : ι → ℝ}
    {x : ι → Point 2} {t : ι → ℝ} {z : Spherical.Atlas.Space} {D R : ℝ}

theorem localized (hz : ‖z‖ = 1) (ha : ∀ i, 0 < a i) (hR : 0 < R) :
    (∫⁻ y, (ball (-z) (8*R)).indicator (potential p a R) y ∂area) ≤
      ENNReal.ofReal (8^3*outerCost + 3*total p a R) := by
  have hu := Spherical.Mixed.Pocket.upper_ball ((norm_neg z).trans hz)
    (by positivity : 0 < 8*R)
  have hh : (R^3)⁻¹ * area.real (ball (-z) (8*R)) ≤ 8^3*outerCost := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hu.trans_eq (by ring)
  rw [lintegral_indicator measurableSet_ball]
  simp only [potential,fun y => Spherical.Atlas.Gap.clipped (D := R) (reach_pos ha p y)]
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
    ENNReal.ofReal_add (mul_nonneg (by norm_num) outerCost_pos.le)
      (mul_nonneg zero_le_three (nonneg ..))]
  refine add_le_add ?_ ((setLIntegral_le_lintegral _ _).trans (above_bound ha p R))
  rw [← ofReal_measureReal (measure_ne_top area _),← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hh

theorem central_bound (hy : ∀ i, 2*R⁻¹ ≤ QFTInfra.Foundation.radius (x i))
    (y : Point 2) (h : QFTInfra.Foundation.radius y < R⁻¹) :
    R⁻¹ ≤ Network.Flow.reach x t (Network.Volume.center y) := by
  obtain ⟨i,hi⟩ := Network.Flow.reach_attained (z := x) (s := t) (Network.Volume.center y)
  rw [hi]
  refine le_trans ?_ (le_max_left ..)
  have he := dist_triangle (Network.Volume.center (x i)) (Network.Volume.center y) (Network.Volume.center 0)
  rw [dist_comm (Network.Volume.center (x i)) (Network.Volume.center y),dist_center,dist_center,dist_center,
    sub_zero,sub_zero] at he
  rw [dist_center]
  linarith only [h,hy i,he]

set_option maxHeartbeats 600000 in
theorem local_point (hz : ‖z‖ = 1) (ha : ∀ i, 0 < a i)
    (ht : ∀ i, a i ≤ unit (x i) * t i) (hR : 0 < R) (hR' : R ≤ 1/2)
    (hx : ∀ i, dist (chart z (x i)) (-z) ≤ R) (hD : 0 ≤ D) (y : Point 2) :
    above D (Network.Flow.reach x t (Network.Volume.center y) / 2) ≤
      ENNReal.ofReal (8^3) * (jac y *
        (ball (-z) (8*R)).indicator (potential (chart z ∘ x) a R) (chart z y)) +
      ENNReal.ofReal (4^3) * radial R⁻¹ (4*D+2*R⁻¹) y := by
  have hu := inv_pos.mpr hR
  have h₂ : 2 ≤ R⁻¹ := (le_inv_comm₀ two_pos hR).mpr (by simpa only [one_div] using hR')
  rcases le_or_gt R⁻¹ (QFTInfra.Foundation.radius y) with h|h
  · rw [indicator_of_mem (interior hz hR _ h)]
    refine (pointwise z ha ht hR D y).trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
    rw [tail,polar,radial,max_eq_left (h₂.trans h),max_eq_left h]
    split
    · next hi => rw [ite_eq_left (by linarith only [hi,h₂])]
    exact zero_le
  have hr := central_bound (t := t) (R := R)
    (fun i => outside hz hR (by linarith only [hR']) _ (hx i)) y h
  refine le_add_of_nonneg_of_le zero_le ?_
  rw [radial,max_eq_right h.le,ite_eq_left (by linarith only [hD,hu])]
  rcases le_total D (Network.Flow.reach x t (Network.Volume.center y)/2) with hd|hd
  · rw [above_zero hd]
    exact zero_le
  have hp := half_pos (hu.trans_le hr)
  refine ((le_add_of_nonneg_left zero_le).trans_eq (above_eq hp hd).symm).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),← div_eq_inv_mul,
    div_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ hu.le (by linarith only [hr,hu]) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded
end
