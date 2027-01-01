module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Single
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reassemble the connected pair using the two variable contact coefficients.
The distance condition is enforced by the inner gate in the spatial moment. -/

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

theorem pair {s : ℝ} (hr : Arm F P r X) (hs : Arm F P s X)
    (hsr : s ≤ r) (hd : 20*r ≤ dist (F.position 0) (F.position z)) :
    Jet (n+1) (X^93) (fun t =>
      F.pair r s z (affine f g (t/2/2/2)) (affine ω b (t/2/2/2)) *
        ratio F M f g (t/2/2/2)^2) := by
  obtain ⟨K,hk,hy⟩ := hr.slot 0
  obtain ⟨L,hl,hz⟩ := hs.slot z
  have hp : Mark F P r 0 (spin F 0) (Source.Expansion.sensorPrice F (P.L+1)) := .sensor _
  have hq : Mark F P s z (spin F z) (Source.Expansion.sensorPrice F (P.L+1)) := .sensor _
  have h₁ := h.paired hr.ready hs.ready hsr hd hy hz hk hl
  have h₂ := h.paired hr.ready hs.ready hsr hd hy hq hk h.signalPrice
  have h₃ := h.paired hr.ready hs.ready hsr hd hp hz h.signalPrice hl
  have h₄ := h.paired hr.ready hs.ready hsr hd hp hq h.signalPrice h.signalPrice
  have c := h.coefficientJet hr 0
  have d := h.coefficientJet hs z
  have hu := Jet.minus h.large h₁.narrow (Jet.multiply h.large d h₂)
  have hv := Jet.minus h.large h₃.narrow (Jet.multiply h.large d h₄)
  refine (Jet.minus h.large hu.narrow (Jet.multiply h.large c.narrow hv)).congr fun t _ => ?_
  let a := affine f g (t/2/2/2)
  let l := affine ω b (t/2/2/2)
  have h₀ : CompactSource a := Source.Expansion.compact h.segment.base h.segment.direction _
  change _ = cov F a (F.insert r 0 a l) (F.insert s z a l) * _
  rw [Frame.insert_mask,Frame.insert_mask]
  have he := Source.Cloud.cov_difference (h.weight (t/2/2/2))
    (hy.bounded h.segment.smooth h₀) (hz.bounded h.segment.smooth h₀)
    (hp.bounded h.segment.smooth h₀) (hq.bounded h.segment.smooth h₀)
    (localFee F r 0 f g ω b (t/2/2/2)) (localFee F s z f g ω b (t/2/2/2))
  change _ = cov F a (slot F r 0 a - localFee F r 0 f g ω b (t/2/2/2) • spin F 0 a)
    (slot F s z a - localFee F s z f g ω b (t/2/2/2) • spin F z a) * _
  rw [he]
  ring

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
