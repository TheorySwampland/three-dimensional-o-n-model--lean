module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Same.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Arc
import Mathlib.Tactic.Ring

/-! The measured part of the projected force is monotone in both
apertures after the common solitary reading has been subtracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

namespace Same

open Quiet.Chord (joined joined_measurableSet)
open UniqueCFT.Entropy.Sweep.Shoulder (left point rise)

open UniqueCFT.Entropy.Sweep.Shoulder (left_measurableSet point_rise rise_nonneg)

variable {S : Finset Sweep.Site → ℝ} {M a b u v r X d : ℝ}

theorem arc_integrable (hs : StripEntropy S M) (r X a b d : ℝ) :
    IntegrableOn (fun θ => reading S r X a b (rise r θ)) (Icc 0 d) :=
  Integrable.of_bound (measurable_reading S measurable_const measurable_const
    measurable_const measurable_const (Shoulder.measurable_rise measurable_const
      measurable_id')).aestronglyMeasurable M
    (.of_forall fun θ => by rw [Real.norm_eq_abs]; exact TwoSided.pressure_bound hs.site _ _)

theorem cap_anti (hs : StripEntropy S M) (hr : 0 < r)
    (hd : d ∈ Ioc (0:ℝ) (1/2)) (ha : d ≤ a) (hau : a ≤ u) (hu : u < π)
    (hb : 0 < b) (hbv : b ≤ v) (hv : v < π) (X : ℝ) :
    cap S r X u v d ≤ cap S r X a b d := by
  have he := angle_anti (r := r) (X := X) (hd.1.trans_le ha) hau hu hb hbv hv
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hd.1.le
    (clip_integrable S r hd.1.le (arc_integrable hs r X u v d))
    (clip_integrable S r hd.1.le (arc_integrable hs r X a b d)) ?_) (sq_nonneg r)
  intro θ hθ
  refine mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_)
    (sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (Shoulder.Fillet.axis_angle_pi hd).le))
  change reading S r X a b (rise r θ) ≤ reading S r X u v (rise r θ)
  unfold reading
  rw [point_rise hr.le (hau.trans_lt hu)
    (show θ ∈ Icc 0 a from ⟨hθ.1,hθ.2.trans ha⟩),
    point_rise hr.le hu (show θ ∈ Icc 0 u from ⟨hθ.1,hθ.2.trans (ha.trans hau)⟩)]
  exact TwoSided.pressure_antitone hs.submod hs.site (joined_measurableSet _ _ _ _)
    (joined_measurableSet _ _ _ _) he _

theorem cap_sub (hs : StripEntropy S M) (hr : 0 < r) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (hda : d ≤ a) (X b : ℝ) :
    single S r a d - cap S r X a b d =
      r * ∫ y in Ioc 0 (rise r d), reading S r X a b y -
        TwoSided.pressure S (left r a) (-point r a y) := by
  have hi := (Radial.Arc.integrable hs r a).mono_set (Icc_subset_Icc_right hda)
  change clip S r d (Radial.Arc.p S r a) - cap S r X a b d = _
  rw [cap,clip_sub S r hd.1.le hi (arc_integrable hs r X a b d),
    intervalIntegral.integral_of_le hd.1.le,
    (Shoulder.Fillet.rise_integral hr hd _).2,pow_two,mul_assoc,
    ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  unfold Radial.Arc.p
  ring

end Same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
