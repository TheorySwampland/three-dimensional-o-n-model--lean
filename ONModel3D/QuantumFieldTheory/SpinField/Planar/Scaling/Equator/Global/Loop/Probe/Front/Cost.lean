module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Core

/-! The fixed central arc is paid for by the straight arm and the
normal speed of the radial sweep. Both terms are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner
open Arm.Slot (charge)

variable {L M a w d r u φ : ℝ} {S : Finset Sweep.Site → ℝ} {P : Set ℂ}

theorem speed_pos (ha : 0 < a) (ha' : a ≤ π/2) : 0 < 1 - cos a :=
  sub_pos.mpr (cos_below ⟨ha,by linarith only [ha',pi_pos]⟩)

theorem edge_le (hs : Submodular S) (hp : Sweep.Window P) (hu : ∀ z ∈ P, 0 ≤ z.im)
    (ha : 0 < a) (ha' : a ≤ π/2) (hr : 0 < r) (hφ : φ ∈ Ioo a (π-a)) (L : ℝ) :
    sin φ * gain S P L (point r φ) ≤ (1 - cos a)⁻¹ * edge S P L r φ := by
  have hh := central_subset ha.le hφ
  have hc := strictAntiOn_cos
    (show a ∈ Icc 0 π from ⟨ha.le,hφ.1.le.trans hh.2.le⟩)
    (Ioo_subset_Icc_self hh) hφ.1
  rw [edge,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((sin_le_one _).trans ?_)
    (gain_nonneg hs hp L fun h => (point_im hr hh).not_ge (hu _ h))
  rw [le_inv_mul_iff₀ (speed_pos ha ha'),mul_one]
  exact sub_le_sub_left hc.le _

theorem density_le (hs : StripEntropy S M) (hp : Sweep.Window P)
    (hu : ∀ z ∈ P, 0 ≤ z.im) (hL : 0 ≤ L) (ha : 0 < a) (ha' : a ≤ π/2)
    (hr : 0 < r) (hw : 2*L/r ≤ w) (hφ : φ ∈ Ioo a (π-a))
    (hh : Repair.pressure S (tube' r L ∪ P) (point r φ) ≤ ArcLoop.angular S d r u φ) :
    r^2 * density S d r u φ ≤ capCharge S r w φ +
      r^2 * (1 - cos a)⁻¹ * edge S P L r φ := by
  have hv := central_subset ha.le hφ
  have hl : 0 ≤ 2*L/r := by positivity
  have hd := sub_le_sub_left hh (rootMean S r)
  have hm := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (sq_nonneg r) (sin_pos_of_pos_of_lt_pi hv.1 hv.2).le)
  have hg := edge_le hs.submod hp hu ha ha' hr hφ L
  rw [gain_eq hs.site hL hr hv hp (fun h => (point_im hr hv).not_ge (hu _ h))] at hg
  have hc : r^2 * sin φ * (rootMean S r - Repair.pressure S (tube' r L) (point r φ)) ≤
      capCharge S r w φ := by
    rw [straight S hL hr hv]
    exact capCharge_mono hs.submod hs.site hr hv hl (hl.trans hw) hw
  rw [density,← mul_assoc]
  linarith only [hm,hc,mul_le_mul_of_nonneg_left hg (sq_nonneg r)]

theorem band_le (hs : StripEntropy S M) (hp : Sweep.Window P)
    (hu : ∀ z ∈ P, 0 ≤ z.im) (hL : 0 ≤ L) (ha : 0 < a) (ha' : a ≤ π/2)
    (hr : 0 < r) (hw : 2*L/r ≤ w)
    (hh : ∀ φ ∈ Ioo 0 π, Repair.pressure S (tube' r L ∪ P) (point r φ) ≤
      ArcLoop.angular S d r u φ) :
    r^2 * band S d r a (π-a) u ≤ core S a w r +
      (1 - cos a)⁻¹ * (r^2 * bill S P L r) := by
  have hi : IntegrableOn (edge S P L r) (Ioo 0 π) :=
    (edge_observed hs.site hp L measurable_const measurable_id _).integrable
  have ht : IntegrableOn (capCharge S r w) (Ioo a (π-a)) :=
    Integrable.of_bound (measurable_charge S r w).aestronglyMeasurable (r^2 * (2*M))
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact capCharge_abs_le hs.site ..)
  have hsub := central_subset ha.le
  have hb : (∫ φ in Ioo a (π-a), edge S P L r φ) ≤ bill S P L r := by
    apply setIntegral_mono_set hi _ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    exact mul_nonneg (sub_nonneg.mpr (cos_le_one _))
      (gain_nonneg hs.submod hp L fun h => (point_im hr hφ).not_ge (hu _ h))
  have hc : 0 < 1-cos a := speed_pos ha ha'
  rw [band,intervalIntegral.integral_of_le (by linarith only [ha']),
    integral_Ioc_eq_integral_Ioo,← integral_const_mul,mul_left_comm,← mul_assoc]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb (by positivity)))
  rw [core,← integral_const_mul,← integral_add ht
    ((hi.mono_set hsub).const_mul (r^2 * (1-cos a)⁻¹))]
  refine setIntegral_mono_on (((density_integrable hs.site d r u a (π-a)).1.mono_set
    Ioo_subset_Ioc_self).const_mul _) (ht.add ((hi.mono_set hsub).const_mul _)) measurableSet_Ioo ?_
  exact fun φ hφ => density_le hs hp hu hL ha ha' hr hw hφ (hh φ (hsub hφ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
