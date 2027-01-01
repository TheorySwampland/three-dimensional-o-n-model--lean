module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Slot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reassemble the scalar reading after a change of optical length.
A second unmasked reading will use the same denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}

open Source.Insertion (cov mean_sub mean_smul)

namespace Bench

variable (h : Bench F P R H A C X M n f g ω b)
include h

theorem one (hr : Arm F P r X) (z : Site) :
    Jet (n+1) (X^47) (fun t =>
      F.one r z (affine f g (t/2/2)) (affine ω b (t/2/2)) * ratio F M f g (t/2/2)) := by
  obtain ⟨K,hk,hy⟩ := hr.slot z
  have hu := h.basic hr.ready hy hk
  have hv := h.pointJet hr.ready z
  have hw := Jet.multiply h.large (h.coefficientJet hr z) hv.narrow
  refine (Jet.minus h.large hu.narrow.narrow hw).congr fun t _ => ?_
  have hs := Source.Expansion.compact h.segment.base h.segment.direction (t/2/2)
  have hp := Source.Insertion.point_bounded (F := F) h.segment.smooth (F.position z)
  rw [Frame.one,Frame.insert_mask,mean_sub (h.weight _)
    (show IsBoundedObservable (F.mask r z (affine f g (t/2/2)) (shift z F.A)) from
      hy.bounded h.segment.smooth hs) (hp.smul _),mean_smul]
  unfold slot localFee
  ring

theorem paired {Y Z : Family} {s : ℝ} {p : Site} {L : ℝ} (hr : F.Ready P r)
    (hs : F.Ready P s) (hsr : s ≤ r) (hd : 20*r ≤ dist (F.position p) (F.position z))
    (hy : Mark F P r p Y K) (hz : Mark F P s z Z L)
    (hk : Power X 20 K) (hl : Power X 20 L) :
    Jet (n+1) (X^41) (fun t =>
      cov F (affine f g (t/2)) (Y (affine f g (t/2))) (Z (affine f g (t/2))) *
        (ratio F M f g (t/2))^2) := by
  have hu : Posted F P r p Y K := ⟨_,le_rfl,hr,hy⟩
  have hv : Posted F P r z Z L := ⟨_,hsr,hs,hz⟩
  have hh := hu.series hv h.segment hd
  have hm : Power X 41 (8*K*L) := ((Power.const h.large (by norm_num) (by norm_num)).mul hk).mul hl
  refine (hm.jet ((Jet.of_series hh).normalize (pow_pos h.positive 2))).congr fun t _ => ?_
  rw [Source.Expansion.measured,ratio,div_pow,mul_div_assoc]

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
