module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the common scales and charges of the two physical
insertions together. All estimates on a line use the same
denominator, even when the marks have different apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing Rate Edge)
open Critical

structure Schedule (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) where
  P : Pricing ν B
  T : Rate ν
  C : ℝ
  K : ℝ
  H : ℝ
  D : ℝ
  M : ℝ
  N : ℝ
  σ : ℝ
  field : 0 ≤ B
  edge : Edge K
  pos : 0 < K
  holder : 0 ≤ H
  separate : 0 ≤ N
  exponent : σ ∈ Ioc 0 T.E.α

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

namespace Schedule

variable (S : Schedule ν B)

def Q := counter S.T S.C S.D
def high := budget S.P S.C S.Q
def full := wallCharge S.P S.T S.C S.K S.H S.σ S.Q
def fee := errorCost S.P S.T S.C S.K S.H S.σ S.Q

theorem full_nonneg : 0 ≤ S.full := by
  have hh : 0 ≤ S.Q := counter_nonneg ..
  unfold full wallCharge
  positivity

theorem fee_nonneg : 0 ≤ S.fee := by
  have hh : 0 ≤ S.Q := counter_nonneg ..
  have hB := S.field
  have ho := S.P.opening_pos
  have hc := S.P.crossing_pos
  unfold fee errorCost change opening
  positivity

end Schedule

structure Line (F : Frame) {B : ℝ} (S : Schedule F.ν B)
    (a l q x b u v : ℝ) (z : Site) (f g ω : Point 2 → ℝ) : Prop where
  segment : Segment F f g B S.M
  slice : Cloud.Slice F S.C a q x l
  ready : F.Ready S.P l
  slow : q ≤ S.σ/2
  smooth : F.ρ = l^2
  left : u ∈ Icc l b
  right : v ∈ Icc l b
  small : 8*(S.T.margin*b) ≤ 1
  distance : 20*b ≤ dist (F.position 0) (F.position z)
  unit : ∀ p ∈ ({0,z} : Finset Site), |F.correction 1 p ω/a| ≤ S.D
  pairing : ∀ t : ℝ, |t| ≤ 1 → F.Pairing (affine f g t) z (S.T.margin*b) (S.T.margin*b) S.N
  regular : ∀ t : ℝ, |t| ≤ 1 → ∀ p ∈ ({0,z} : Finset Site),
    Cloud.Regular (affine f g t) (F.position p) S.σ S.H b

variable {F : Frame} {S : Schedule F.ν B} {a l q x b u v w r : ℝ}
    {z p : Site} {f g ω : Point 2 → ℝ}

namespace Line

variable (h : Line F S a l q x b u v z f g ω)

include h

theorem range : b ∈ Ioc (0:ℝ) 1 ∧ 8*b ≤ 1 := by
  have hb := h.ready.positive.trans_le (h.left.1.trans h.left.2)
  have ht := S.T.margin_mul hb.le
  exact ⟨⟨hb,by linarith only [h.small,ht]⟩,by linarith only [h.small,ht]⟩

theorem transition (hw : w ∈ Icc l b) : F.Transition S.T w w S.C a q x :=
  h.slice.chain S.T w ⟨hw.1,hw.2.trans h.range.1.2⟩ w
    ⟨le_rfl,by linarith only [h.ready.positive,hw.1]⟩

theorem original (hp : p ∈ ({0,z} : Finset Site)) (hw : w ∈ Icc l b) :
    Leg F S.P b p (actual F a w p ω) (S.high*l^(-(7:ℝ))) :=
  actual_leg h.ready h.smooth hw h.range.2 (h.transition hw) h.slice.size S.field
    (counter_le h.slice (h.unit p hp) ⟨le_rfl,hw.1⟩ (hw.2.trans h.range.1.2) S.T)

theorem modified (hp : p ∈ ({0,z} : Finset Site)) (hw : w ∈ Icc l b) (hr : r ∈ Icc l b) :
    Leg F S.P b p (corrected F a (max w r) r p ω) (S.high*r^(-(7:ℝ))) := by
  have hh := max_le hw.2 hr.2
  have he : max w r ∈ Icc l b := ⟨hw.1.trans (le_max_left ..),hh⟩
  exact corrected_leg (h.ready.extend hr.1 (by linarith only [h.range.2,hr.2]))
    ⟨le_max_right ..,hh⟩ h.range.2 (h.transition he) h.slice.size S.field
    (counter_le h.slice (h.unit p hp) ⟨hr.1,le_max_right ..⟩ (hh.trans h.range.1.2) S.T)

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
