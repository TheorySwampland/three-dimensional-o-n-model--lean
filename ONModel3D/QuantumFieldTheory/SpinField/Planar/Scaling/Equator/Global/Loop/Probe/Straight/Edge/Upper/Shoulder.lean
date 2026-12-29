module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Upper.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Angle
public import UniqueCFT.Entropy.Inner.Radial.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Integrating one isolated shoulder keeps the straight charge with its
exact coefficient. The error is confined to the opening of the shoulder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {n : ℕ} {M q t D : ℝ}

open UniqueCFT.Entropy.Sweep.Shoulder (isolated integrable_isolated soloError)

def shoulderDensity (S : Finset Sweep.Site → ℝ) (β t θ : ℝ) :=
  sin θ * ((exp t)^2 * isolated S (exp t) β θ)

theorem integrable_shoulderDensity (hs : StripEntropy S M) (β t : ℝ) :
    IntegrableOn (shoulderDensity S β t) (Ioc 0 (β/2)) :=
  (((integrable_isolated hs.site (exp t) β 0 (β/2)).const_mul ((exp t)^2)).continuousOn_mul
    continuous_sin.continuousOn).1

theorem shoulder_mass (hs : StripEntropy S M) (hf : FlipInvariant S) {β : ℝ}
    (hb : β ∈ Ioc (0:ℝ) (1/2000000)) (t : ℝ) :
    (∫ θ in Ioc 0 (β/2), shoulderDensity S β t θ) ≤
      Side.debit S β t + straightLog S t / 2 := by
  have hu : 2*β ∈ Ioc (0:ℝ) (1/1000000) :=
    ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
  have hi : IntegrableOn (fullCharge S (exp t)) (Ioc 0 (π/2)) :=
    Integrable.of_bound (measurable_fullCharge S _).aestronglyMeasurable _ <|
      .of_forall fun θ => by rw [Real.norm_eq_abs]; exact fullCharge_abs_le hs.site _ _
  have hsub : Ioc 0 (β/2) ⊆ Ioc 0 (π/2) :=
    Ioc_subset_Ioc_right (by linarith only [hb.2, pi_gt_three])
  have hmono : (∫ θ in Ioc 0 (β/2), fullCharge S (exp t) θ) ≤
      ∫ θ in Ioc 0 (π/2), fullCharge S (exp t) θ := by
    refine setIntegral_mono_set hi ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have ht : θ ∈ Ioo 0 π := ⟨hθ.1, hθ.2.trans_lt (half_lt_self pi_pos)⟩
    exact ge_of_tendsto (capCharge_tendsto hs.submod hs.site (exp_pos _) ht)
      (eventually_ge_atTop (0:ℝ) |>.mono fun _ hv =>
        capCharge_nonneg hs.submod hs.site (exp_pos _) hv ht)
  have he : 2 * (∫ θ in Ioc 0 (π/2), fullCharge S (exp t) θ) = straightLog S t := by
    rw [integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact fullProfile_mass hs hf (exp_pos _)
  rw [Side.debit, ite_eq_left hu, soloError]
  have hj := integrable_shoulderDensity hs β t
  unfold shoulderDensity at hj ⊢
  rw [integral_sub hj (hi.mono_set hsub)]
  linarith only [he,hmono]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
