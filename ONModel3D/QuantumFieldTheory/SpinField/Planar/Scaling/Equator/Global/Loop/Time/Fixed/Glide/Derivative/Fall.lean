module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Glide.Position
import UniqueCFT.Entropy.Loop.Fillet.Curve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The flat continuation of a circular arc has a moving threshold.
Squaring the positive part makes its derivative agree on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide

open Set Real Filter
open scoped Topology
open UniqueCFT.Entropy.Sweep.Shoulder (drop rise)
open UniqueCFT.Entropy.Sweep.Shoulder.Fillet

variable {s d : ℝ → ℝ} {ds dd t θ : ℝ}

private theorem square_deriv (hd : HasDerivAt d dd t) :
    HasDerivAt (fun v => max 0 (d v)^2) (2 * max 0 (d t) * dd) t := by
  rcases lt_trichotomy (d t) 0 with hn|he|hp
  · rw [max_eq_left hn.le,mul_zero,zero_mul]
    refine (hasDerivAt_const t ((0:ℝ)^2)).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hn)] with v hv
    exact congrArg (fun x : ℝ => x^2) (max_eq_left hv.le)
  · rw [he,max_self,mul_zero,zero_mul]
    have hl : HasDerivWithinAt (fun v => max 0 (d v)^2) 0 {v | d v ≤ 0} t := by
      refine (hasDerivAt_const t ((0:ℝ)^2)).hasDerivWithinAt.congr
        (fun v hv => congrArg (fun x : ℝ => x^2) (max_eq_left hv)) ?_
      rw [he,max_self]
    have hr : HasDerivWithinAt (fun v => max 0 (d v)^2) 0 {v | 0 ≤ d v} t := by
      have hx := hd.fun_pow 2
      simp only [he,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero,zero_mul] at hx
      refine hx.hasDerivWithinAt.congr
        (fun v hv => congrArg (fun x : ℝ => x^2) (max_eq_right hv)) ?_
      rw [he,max_self]
    have hu := hl.union hr
    rwa [show {v | d v ≤ 0} ∪ {v | 0 ≤ d v} = Set.univ by
      ext v; exact iff_of_true (le_total (d v) 0) trivial,hasDerivWithinAt_univ] at hu
  rw [max_eq_right hp.le]
  have hx := hd.fun_pow 2
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hx
  refine hx.congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp)] with v hv
  exact congrArg (fun x : ℝ => x^2) (max_eq_right hv.le)

theorem fall_deriv (hs : HasDerivAt s ds t) (hd : HasDerivAt d dd t) (hp : 0 < s t)
    (hc : 0 < cos θ) (he : max 0 (d t) = s t * sin θ) :
    HasDerivAt (fun v => drop (s v) (max 0 (d v)))
      (ds - (ds - sin θ * dd) / cos θ) t := by
  have hv : √((s t)^2 - max 0 (d t)^2) = s t*cos θ := by
    rw [he,arc_sqrt hp hc.le]
  have hh : (s t)^2 - max 0 (d t)^2 ≠ 0 := by
    intro hz
    rw [hz,sqrt_zero] at hv
    exact (mul_pos hp hc).ne hv
  apply (hs.sub (((hs.fun_pow 2).sub (square_deriv hd)).sqrt hh)).congr_deriv
  simp only [Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [hv,he]
  field_simp

theorem normal_coord {s L x : ℝ} (hs : 0 < s) (hx : x ≤ 0) :
    max 0 (x+s*sin L) = s * sin (normal s L x) := by
  by_cases he : x ≤ -(s*sin L)
  · rw [normal,phase_left hs (by simpa using he),sin_zero,mul_zero,max_eq_left]
    linarith only [he]
  have hv : coord s 0 L x ∈ Icc 0 (s*sin L) := by
    unfold coord
    constructor <;> linarith only [hx,he]
  rw [normal,phase_arc hs hv]
  simp only [coord,add_zero] at hv ⊢
  exact max_eq_right hv.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Glide
end
