module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Bench
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar mark and point are measured before the correction is inserted.
Both use the same affine background and the same partition function. -/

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

def ratio (F : Frame) (M : ℝ) (f g : Point 2 → ℝ) (t : ℝ) :=
  F.mass (affine f g t) / M

def localFee (F : Frame) (r : ℝ) (z : Site) (f g ω b : Point 2 → ℝ) (t : ℝ) :=
  F.correction r z (affine ω b t) * affine f g t (F.position z)

def slot (F : Frame) (r : ℝ) (z : Site) : Family :=
  fun f => F.mask r z f (shift z F.A)

def spin (F : Frame) (z : Site) : Family := fun _ => F.point (F.position z)

theorem Arm.slot (h : Arm F P r X) (z : Site) :
    ∃ K, Power X 20 K ∧ Mark F P r z (Variation.slot F r z) K := by
  obtain ⟨q,rfl,hq,hf,hK⟩ := h.guard z
  unfold Variation.slot
  rw [← hq]
  exact ⟨_,hK,.cut q hf⟩

namespace Bench

variable (h : Bench F P R H A C X M n f g ω b)
include h

theorem weight (t : ℝ) : IsBoundedObservable (F.weight (affine f g t)) :=
  Frame.covered_weight h.segment.smooth
    (Source.Expansion.compact h.segment.base h.segment.direction t)

theorem normalize {Y : Observable} (t : ℝ) :
    Source.Expansion.raw F (affine f g t) Y / M =
      F.mean (affine f g t) Y * ratio F M f g t := by
  have hm : 0 < F.mass (affine f g t) := Source.Insertion.mass_pos (h.weight t)
  change _ = Source.Expansion.raw F (affine f g t) Y / F.mass (affine f g t) *
    (F.mass (affine f g t) / M)
  rw [← mul_div_assoc,div_mul_cancel₀ _ hm.ne']

theorem measure : Series 2 (ratio F M f g) := by
  have hs := h.segment.mass_series P.wall
  refine ((hs.scale M⁻¹).mono ?_).congr fun t _ => ?_
  · rw [abs_of_pos (inv_pos.mpr h.positive),← two_mul]
    exact le_of_eq (by have := h.positive; field_simp)
  rw [ratio,div_eq_inv_mul]

theorem basic {Y : Family} (hr : F.Ready P r) (hy : Mark F P r z Y K)
    (hk : Power X 20 K) :
    Jet (n+1) (X^21) (fun t =>
      F.mean (affine f g t) (Y (affine f g t)) * ratio F M f g t) := by
  refine (hk.twice.jet ((Jet.of_series (hy.single hr h.segment)).divide
    h.positive (show K*M + K*M = 2*K*M by ring))).congr fun t _ => h.normalize t

theorem pointJet (hr : F.Ready P r) (z : Site) :
    Jet (n+1) (X^21) (fun t =>
      F.mean (affine f g t) (F.point (F.position z)) * ratio F M f g t) :=
  h.basic (Y := spin F z) hr (Mark.sensor z) h.signalPrice

theorem coefficientJet (hh : Arm F P r X) (z : Site) :
    Jet (n+1) (X^24) (fun t => localFee F r z f g ω b (t/2)) := by
  let y := F.position z
  have hn : Power X 1 ((n:ℝ)+1) := by simpa only [Nat.cast_succ] using h.order
  have hk := (hn.mul h.coefficient).jet
    (jet_optical h.segment.free h.uniform (F.t+ω y) (h.bound y))
  have hv := (Jet.const (n := n+1) (F.count r - 3)).add hk
  have hj : Jet (n+1) (X^21) (fun t => F.correction r z (affine ω b t)) := by
    refine (hv.mono (by
      exact ((hh.count.add (Power.mk h.large hk.nonneg le_rfl)).bound :
        _ ≤ X^21))).congr fun t _ => ?_
    simp only [Frame.correction,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,y]
    ring
  have hf := h.height.mono (abs_nonneg _) (h.base.bound y)
  have hg := h.height.mono (abs_nonneg _) (h.tangent.bound y)
  have hi := (hf.add hg).jet ((Jet.const (n := n+1) (f y)).add (Jet.const (g y)).times)
  exact Jet.multiply h.large hj hi

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
