module

public import UniqueCFT.Entropy.Inner.Polygon.Partial
public import UniqueCFT.Entropy.Loop.Anchor.Order
public import UniqueCFT.Entropy.Loop.Corner.Half
import Mathlib.Tactic.LinearCombination

/-! # Two finite sweeps separated by one inclined generator

The right support line is parallel to the new segment. Its normal
orders both horizontal increments, including the inserted middle
parallelogram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

def normal (a : Circle) (z : ℂ) := ((rotation a).symm z).im

theorem normal_eq (a : Circle) (z : ℂ) :
    normal a z = (a:ℂ).re * z.im - (a:ℂ).im * z.re := by
  obtain ⟨w,rfl⟩ := (rotation a).surjective z
  rw [normal,LinearIsometryEquiv.symm_apply_apply,rotation_apply,Complex.mul_im,Complex.mul_re]
  have hh := Complex.sq_norm (a:ℂ)
  rw [Circle.norm_coe,one_pow,Complex.normSq_apply] at hh
  linear_combination w.im * hh

theorem normal_add (a : Circle) (z w : ℂ) :
    normal a (z+w) = normal a z + normal a w := by
  rw [normal,normal,normal,map_add,Complex.add_im]

theorem normal_sub (a : Circle) (z w : ℂ) :
    normal a (z-w) = normal a z - normal a w := by
  rw [normal,normal,normal,map_sub,Complex.sub_im]

theorem normal_real (a : Circle) (u : ℝ) : normal a (u:ℂ) = -(a:ℂ).im * u := by
  rw [normal_eq,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem normal_tangent (a : Circle) (u : ℝ) : normal a (u • (a:ℂ)) = 0 := by
  rw [normal_eq,Complex.real_smul,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem normal_smul (a : Circle) (u : ℝ) (z : ℂ) :
    normal a (u • z) = u * normal a z := by
  rw [normal,normal,map_smul,Complex.smul_im,smul_eq_mul]

theorem tangent_im (a : Circle) (u : ℝ) : (u • (a:ℂ)).im = u * (a:ℂ).im := by
  rw [Complex.smul_im,smul_eq_mul]

def front (A : Set ℂ) (h : ℝ) := extend A 0 h \ A

theorem front_window {A : Set ℂ} (hw : Sweep.Window A) (ho : IsOpen A) (h : ℝ) :
    Sweep.Window (front A h) := (window_extend hw ho _ _).sdiff hw

/-- One increase of an oblique side, with an interior half disk
centered at its original support point. -/
structure Slant (A B : Set ℂ) (a : Circle) (x : ℂ) (h r : ℝ) : Prop where
  down : (a:ℂ).im < 0
  width : 0 < h
  radius : 0 < r
  source : Convex ℝ A
  target : Convex ℝ B
  segment : ∀ z : ℂ, z ∈ B ↔ ∃ s ∈ Icc 0 h, z - s • (a:ℂ) ∈ A
  support : ∀ z ∈ A, normal a (z-x) < 0
  inset : ∀ w ∈ Step.halfDisk r, rotation a w + x ∈ A

namespace Slant

variable {A B : Set ℂ} {a : Circle} {x z : ℂ} {h r : ℝ}
variable (p : Slant A B a x h r)

include p

theorem move {s : ℝ} (hs : s ∈ Icc 0 h) (hz : z ∈ A) : z + s • (a:ℂ) ∈ B :=
  (p.segment _).mpr ⟨s,hs,by rw [add_sub_cancel_right]; exact hz⟩

theorem subset : A ⊆ B := by
  intro z hz
  simpa only [zero_smul,add_zero] using p.move ⟨le_rfl,p.width.le⟩ hz

theorem upper (hz : z ∈ B) : normal a z < normal a x := by
  obtain ⟨s,_,hs⟩ := (p.segment z).mp hz
  have he := p.support _ hs
  rw [normal_sub,normal_sub,normal_tangent,sub_zero] at he
  exact sub_neg.mp he

theorem inner {d : ℝ} (hd : 0 < d) (hd' : d < r) : x - (d:ℂ) ∈ A := by
  let w := (rotation a).symm (-(d:ℂ))
  have hw : w ∈ Step.halfDisk r := by
    constructor
    · rw [mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map,norm_neg,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hd]
      exact hd'
    change normal a (-(d:ℂ)) < 0
    rw [← Complex.ofReal_neg, normal_real]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr p.down) (neg_lt_zero.mpr hd)
  have hh := p.inset w hw
  rw [LinearIsometryEquiv.apply_symm_apply,neg_add_eq_sub] at hh
  exact hh

end Slant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
