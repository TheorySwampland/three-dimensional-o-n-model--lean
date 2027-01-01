module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the spatial jets with their exact weights. Terms excluded by the inner
cutoff have zero cost even when the two insertions overlap. -/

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

open Equator.Quiet.Profile.Insertion (cut cut_mem cut_zero cut_one)
open Source.Insertion (coefficient)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {L d : ℝ}

theorem Jet.weighted {i j : ℕ} {T : Finset Site} {a : Site → ℝ} {Y : Site → ℝ → ℝ}
    (ha : Power X i (∑ z ∈ T, |a z|))
    (hh : ∀ z ∈ T, a z ≠ 0 → Jet n (X^j) (Y z)) :
    Jet n (X^(i+j)) (fun t => ∑ z ∈ T, a z * Y z t) := by
  have h (z) (hz : z ∈ T) : Jet n (|a z| * X^j) (fun t => a z * Y z t) := by
    by_cases he : a z = 0
    · simp only [he,abs_zero,zero_mul]
      simpa only [abs_zero] using Jet.const (n := n) 0
    exact (hh z hz he).scale _
  have hp := zero_le_one.trans ha.one
  exact (Jet.sum (a := fun z => |a z| * X^j) (F := fun z t => a z * Y z t) h).mono (by
    rw [← Finset.sum_mul,pow_add]
    exact mul_le_mul_of_nonneg_right ha.bound (by positivity))

namespace Bench

variable (h : Bench F P R H A C X M n f g ω b)
include h

theorem totalJet (hr : Arm F P r X) (hL : 1 ≤ L) (hl : Power X 1 L) :
    Jet (n+1) (X^55) (fun t => Ward.total F r L (affine f g (t/2/2)) (affine ω b (t/2/2))
      * ratio F M f g (t/2/2)) := by
  refine (Jet.weighted (clip_volume hr.ready.time hL hl)
    (Y := fun z t => F.one r z (affine f g (t/2/2)) (affine ω b (t/2/2)) *
      ratio F M f g (t/2/2)) (fun z _ _ => h.one hr z)).congr fun t _ => ?_
  rw [Ward.total,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

theorem momentJet {s : ℝ} (hr : Arm F P r X) (hs : Arm F P s X) (hsr : s ≤ r)
    (hd : 20*r ≤ d) (hL : 1 ≤ L) (hl : Power X 1 L) (i : Fin 3) :
    Jet (n+1) (X^101) (fun t => F.moment r s d L (affine f g (t/2/2/2))
      (affine ω b (t/2/2/2)) i * ratio F M f g (t/2/2/2)^2) := by
  refine (Jet.weighted (moment_volume hr.ready.time hL hl d i)
    (Y := fun z t => F.pair r s z (affine f g (t/2/2/2)) (affine ω b (t/2/2/2)) *
      ratio F M f g (t/2/2/2)^2)
    (fun z _ hz => h.pair hr hs hsr (apart hr.ready.positive hd hz))).congr fun t _ => ?_
  rw [Frame.moment,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
