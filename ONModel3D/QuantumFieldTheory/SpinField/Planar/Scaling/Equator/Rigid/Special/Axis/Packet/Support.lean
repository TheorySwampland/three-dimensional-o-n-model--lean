module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Change
import Mathlib.Tactic.Linarith

/-! A compact support inside the interval maps into the positive axis.
The real boundary formulas avoid the pole at all sufficiently small skews. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Tip (past skew center)
variable {a b u R : ℝ}

theorem start_image (q : ℝ) (hR : 0 < R) (ha : 4*R < a) (hb : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) {y : ℝ} (hy : y ∈ tsupport (start q a b g)) :
    ∃ x ∈ Icc (-R) R, Tip.unit a b * y = past a b x := by
  obtain ⟨x,hx,he⟩ := Poisson.squeeze_image q hR hs (small hR hb)
    (start_support q a b g hy)
  change x/(1+(-1/b)*x) = y-Tip.join a b at he
  refine ⟨x,hx,?_⟩
  rw [← Tip.past_eq (by linarith only [hR,ha]) (by linarith only [hR,hb]) (point hR ha hb hx),
    he]
  congr 1
  ring

theorem start_positive (q : ℝ) (hR : 0 < R) (ha : 4*R < a) (hb : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) : tsupport (start q a b g) ⊆ Ioi 0 := by
  intro y hy
  obtain ⟨x,hx,he⟩ := start_image q hR ha hb hs hy
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  exact pos_of_mul_pos_right ((Tip.past_pos ha' hb' (point hR ha hb hx)).trans_eq he.symm)
    (Tip.unit_pos ha' hb').le

theorem pole (q : ℝ) (hR : 0 < R) (ha : 4*R < a) (hb : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) (hn : a*u+b ≠ 0)
    (hk : |skew a b u| ≤ (4*R)⁻¹) :
    ∀ y ∈ tsupport (start q a b g), 1+Tip.unit a b*u*y ≠ 0 := by
  intro y hy
  obtain ⟨x,hx,he⟩ := start_image q hR ha hb hs hy
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hi := point hR ha hb hx
  rw [mul_comm _ u,mul_assoc,he,Tip.split ha' hb' hi hn]
  exact mul_ne_zero (mul_ne_zero (div_pos (add_pos ha' hb') (sub_pos.mpr hi.2)).ne'
    (Tip.center_ne ha' hb' hn)) (Poisson.denom hR hk (abs_le.mpr hx)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
