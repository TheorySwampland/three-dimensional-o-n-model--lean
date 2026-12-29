module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.History.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Align
import Mathlib.Tactic.Ring

/-! Signed coordinates of a swept region, with time running backwards from the current tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Loop.Probe.Turn
open scoped ComplexConjugate

theorem trail_measurable (j : End) (R r u : ℝ) : MeasurableSet (trail j R r u) := by
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨v,hv,hd⟩
  cases j
  · refine Filter.mem_of_superset (x := {w : ℂ |
      (w.re - (R+r)*sin v)^2 + (w.im - (R - (R+r)*cos v))^2 < r^2}) ?_ (fun _ hw => ⟨v,hv,hw⟩)
    exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds hd
  refine Filter.mem_of_superset (x := {w : ℂ |
    (w.re - (R+r)*sin v)^2 + (w.im - ((R+r)*cos v - (R+2*r)))^2 < r^2}) ?_ (fun _ hw => ⟨v,hv,hw⟩)
  exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds hd

variable {R r u : ℝ}

def face (j : End) (r : ℝ) (z : ℂ) : ℂ :=
  match j with
  | .inner => -conj z
  | .outer => -z + Complex.mk 0 (-(2*r))

theorem face_mem (j : End) (hr : 0 < r) (R u : ℝ) (z : ℂ) :
    face j r (align (R+r) r u z) ∈ trail j R r u ↔ z ∈ ArcLoop.region (R+r) r 0 u := by
  have he (v : ℝ) :
      ( (face j r (align (R+r) r u z)).re - (R+r)*sin v)^2 +
      ( (face j r (align (R+r) r u z)).im - (match j with
        | .inner => R - (R+r)*cos v
        | .outer => (R+r)*cos v - (R+2*r)))^2 = dist z (ArcLoop.orbit (R+r) (u-v))^2 := by
    rw [← align_dist (R+r) r u v z]
    cases j <;> simp only [face, Complex.neg_re, Complex.neg_im, Complex.add_re,
      Complex.add_im, Complex.conj_re, Complex.conj_im] <;> ring
  rw [ArcLoop.mem]
  constructor
  · rintro ⟨v,hv,hd⟩
    refine ⟨u-v,⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩,?_⟩
    rw [← sq_lt_sq₀ dist_nonneg hr.le, ← he]
    cases j <;> exact hd
  rintro ⟨v,hv,hd⟩
  refine ⟨u-v,⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩,?_⟩
  have hd' := (sq_lt_sq₀ dist_nonneg hr.le).mpr hd
  rw [← sub_sub_cancel u v] at hd'
  rw [← he] at hd'
  cases j <;> exact hd'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
