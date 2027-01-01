module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Ledger
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pair the true, unmasked insertions with the localized sensor.
The coefficient does not depend on the location or curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open scoped ContDiff
open Leibniz (Bounded)

variable {D A A' H τ L E C K G F : ℝ}

def localRead (d : Data) (u R : ℝ) (x : Point 2) :=
  ∫ v, (tile d u R x).portion d.F d.w d.ε (window d R) v

def Budgeted (d : Data) (u R ℓ : ℝ) (x : Point 2) (D A H : ℝ) :=
  Trial (tile d u R x) d.F d.w ℓ (unit d u x) (aim d x) D A H

namespace Coeff
variable (h : Coeff F G L E K)
include h

theorem alone (b : Box d u R ℓ x) (e : Unmasked d)
    (f : Budgeted d u R ℓ x D A H) (ha : 0 ≤ A) (hh : 0 ≤ H) :
    |localRead d u R x| ≤ constant F G E K*R*(A+H)*cost R := by
  obtain ⟨_,hr⟩ := b.assembly (h.amplitude b)
  exact (hr.bound (h.regular b) (clear b.valid u R x) h.third h.test
    (fee hr (plain_window e b.motion R x) (Trial.smooth f) (h.amplitude b)
      (Trial.price f))).trans (h.first_bound b ha hh)

theorem both (b : Box d u R ℓ x) (c : Box (vary d τ) u R ℓ x)
    (e : Unmasked d) (e' : Unmasked (vary d τ))
    (hd : deep d) (hd' : deep (vary d τ))
    (f : Budgeted d u R ℓ x D A H) (f' : Budgeted (vary d τ) u R ℓ x D A' H)
    (ha : 0 ≤ A) (ha' : 0 ≤ A') (hh : 0 ≤ H)
    (hs : d.s/2 ≤ τ) (ht : τ ≤ d.s) (hr : 10^6*d.s ≤ R) :
    |localRead d u R x-localRead (vary d τ) u R x| ≤
      constant F G E K*R*costDiff d.s ℓ A A' H*cost R := by
  obtain ⟨_,r⟩ := b.assembly (h.amplitude b)
  obtain ⟨_,r'⟩ := c.assembly (h.amplitude c)
  have he := plain_window e b.motion R x
  have he' := plain_window e' c.motion R x
  have h₁ := fee r' he' (Trial.smooth f') (h.amplitude c) (Trial.price f')
  have h₂ := fee_difference r r' he he' (Trial.smooth f) (Trial.smooth f')
    (h.amplitude b) (fun i => (h.amplitude c i).1)
    (h.change b c hd hd' rfl ht hr)
    (Trial.difference f f' rfl rfl rfl rfl ht) (Trial.price f')
  have hp := mul_pos (mul_pos (zero_lt_one.trans_le h.fourth) b.gain_pos) (cost_pos b.positive)
  have hq := h.regular c
  have hv := h.sensor b c hs ht hr
  have hw := clear c.valid u R x
  exact (comparison (P := tile d u R x) (T := tile (vary d τ) u R x)
    (W := window d R) (Z := window (vary d τ) R) (h.regular b) hq hp hv
    h.third h.test r r' (clear b.valid u R x) hw h₁ h₂).trans
      (h.second_bound b ha ha' hh)

end Coeff
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
