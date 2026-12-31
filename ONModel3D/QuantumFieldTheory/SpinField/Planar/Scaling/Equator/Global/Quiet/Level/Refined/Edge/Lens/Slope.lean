module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Control the slope on either side of the common chord. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

namespace Lens

structure Angle (a b p : ℂ) (w : ℝ) : Prop where
  width : w ∈ Icc 0 1
  acute : 0 < (turn p a b).re
  order : 0 ≤ (turn p a b).im
  ratio : (turn p a b).im ≤ w*(turn p a b).re

theorem angle (hpa : dist p a = r) (hpb : dist p b = s)
    (hqa : dist q a = r) (hqb : dist q b = s) (hne : p ≠ q)
    (hc : 0 < c) (hh : 0 < h) (hr : r ∈ Icc c C) (hs : s ∈ Icc c C)
    (hd : dist a b ≤ r+s-c) (he : dist p q ≤ C*h)
    (hw : 2*C^2/c^2*h ≤ 1) (ho : 0 ≤ (turn p a b).im) :
    Angle a b p (2*C^2/c^2*h) := by
  have hu := minor hpa hpb hqa hqb hne he hr.2 hs.2
  have hx : 2*C^2/c^2*h*(c^2/2) = C^2*h := by field_simp
  have hy : |(turn p a b).im| ≤ c^2/2 := hu.trans (hx.symm.le.trans
    (mul_le_of_le_one_left (by positivity) hw))
  have hz := major hpa hpb hc hr.1 hs.1 hd hy
  exact ⟨⟨by positivity,hw⟩,lt_of_lt_of_le (by positivity) hz,ho,
    (le_abs_self _).trans (hu.trans (hx.symm.le.trans
      (mul_le_mul_of_nonneg_left hz (by positivity))))⟩

variable {w : ℝ}

theorem Angle.forward (H : Angle a b p w) {v : ℂ} (hv : 0 < v.im)
    (ht : (turn p a b).re*v.im ≤ (turn p a b).im*v.re) :
    0 < v.re ∧ |v.im| ≤ w * |v.re| ∧ ‖v‖ ≤ 2*v.re := by
  have hr := pos_of_mul_pos_right ((mul_pos H.acute hv).trans_le ht) H.order
  have hi : v.im ≤ w*v.re := by
    apply le_of_mul_le_mul_left _ H.acute
    linarith only [ht,mul_le_mul_of_nonneg_right H.ratio hr.le]
  rw [abs_of_pos hv,abs_of_pos hr]
  have he := Complex.norm_le_abs_re_add_abs_im v
  rw [abs_of_pos hv,abs_of_pos hr] at he
  exact ⟨hr,hi,by linarith only [he,hi,mul_le_of_le_one_left hr.le H.width.2]⟩

theorem Angle.back (H : Angle a b p w) {v : ℂ} (hv : v.im ≤ 0)
    (ht : (turn p a b).im*v.re < (turn p a b).re*v.im) : v ∈ rear w := by
  have hr : v.re ≤ 0 := by
    by_contra! he
    exact ht.not_ge ((mul_nonpos_of_nonneg_of_nonpos H.acute.le hv).trans
      (mul_nonneg H.order he.le))
  refine ⟨hr,?_⟩
  rw [abs_of_nonpos hv,abs_of_nonpos hr]
  apply le_of_mul_le_mul_left _ H.acute
  linarith only [ht,mul_le_mul_of_nonpos_right H.ratio hr]

end Lens

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
