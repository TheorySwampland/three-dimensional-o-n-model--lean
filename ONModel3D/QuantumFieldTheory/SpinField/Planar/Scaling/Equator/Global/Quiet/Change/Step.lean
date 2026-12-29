module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two ends share one increasing contribution. Enlarging the
cutoff controls each decreasing contribution, so the signed change at
the larger cutoff suffices for the lower bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop Time.Fixed
open NonGaussian (betaChi)
open Plane (entropy)

variable {S : Finset Sweep.Site → ℝ} {M a u b c r R : ℝ}

theorem transfer_sub (S : Finset Sweep.Site → ℝ) (hr : 0 < r) (hR : 0 < R) (b c : ℝ) :
    transfer S c R r - transfer S b R r =
      2*π*((R+r)/r) * (r*(Shoulder.force S r R c - Shoulder.force S r R b)) := by
  simp only [transfer,Radial.endpoint,loopProfile,exp_log hr,exp_log hR]
  field_simp
  ring

theorem change (hs : StripEntropy S M) (hi : Shoulder.Balance S (1/2))
    (hr : 0 < r) (hR : 0 < R) (hb : b ∈ Ioc 0 (1/2:ℝ)) (hc : c ∈ Icc b (1/2))
    (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ b) :
    shoulders S c a R r - shoulders S b a R r ∈
      Icc (shoulders S c u R r - shoulders S b u R r -
        (transfer S c R r - transfer S b R r)) (transfer S c R r - transfer S b R r) := by
  have hc' := hc.2.trans_lt hi.angle
  have hu' := hu.trans (hc.1.trans hc'.le)
  have hp := cross_integrable hs r R b c u
  have hl := portion S r ha hau hu' hp (Chord.mixed_integrable hs r R b u)
    (fun θ _ => at_left hs hR hb.1 hc.1 hc' r θ)
  have hm := portion S r ha hau hu' hp (Chord.mixed_integrable hs r R c u)
    (fun _ hθ => at_right hs hr hb.1 hc.1 hc' R (Icc_subset_Icc_right hu hθ))
  have hn := portion S r ha hau hu' (Chord.same_integrable hs r (R+2*r) b u)
    (Chord.same_integrable hs r (R+2*r) c u)
    (fun _ hθ => outside hs hr hb.1 hc.1 hc' (R+2*r) (Icc_subset_Icc_right hu hθ))
  have hg := gain hs hi hr hR hb hc (ha.trans hau) hu'
  rw [Time.Fixed.inner] at hg
  rw [transfer_sub S hr hR]
  simp only [shoulders,Time.Fixed.inner,Time.Fixed.outer,← mul_sub]
  have hpos : 0 ≤ 2*π*((R+r)/r) := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hl.1,hm.2,hn.2,hg]) hpos,
    mul_le_mul_of_nonneg_left (by linarith only [hl.2,hm.1,hn.1,hg]) hpos⟩

theorem step {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {w a : ℝ}
    (hw : w ∈ Ioc 0 (1/64:ℝ)) (ha : a ∈ Ioc 0 (w/2)) :
    ∀ b ∈ Icc w (2*w), ∀ R r, 0 < R → 0 < r →
      shoulders (entropy ν) (2*b) a R r - shoulders (entropy ν) b a R r ∈
        Icc (shoulders (entropy ν) (2*b) (w/2) R r -
          shoulders (entropy ν) b (w/2) R r -
          (transfer (entropy ν) (2*b) R r - transfer (entropy ν) b R r))
          (transfer (entropy ν) (2*b) R r - transfer (entropy ν) b R r) := by
  obtain ⟨_,_,hc,_,hm⟩ := Prior.rectangle
  have hi := Radial.balance (Plane.box hν) (Plane.strip hν)
    (Probe.Straight.Side.exterior hν) hc hm
  intro b hb R r hR hr
  have h := hw.1.trans_le hb.1
  exact change (Plane.strip hν) hi hr hR ⟨h,by linarith only [hb.2,hw.2]⟩
    ⟨by linarith only [h],by linarith only [hb.2,hw.2]⟩ ha.1.le ha.2
    ((half_le_self hw.1.le).trans hb.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
