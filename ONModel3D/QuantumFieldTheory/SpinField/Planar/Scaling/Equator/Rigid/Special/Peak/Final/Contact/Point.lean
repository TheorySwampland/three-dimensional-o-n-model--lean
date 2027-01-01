module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Line.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The compensated one-point estimate also controls the
unmarked spin at the origin. The two positive changes meet
at the same tilted field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Contact

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_deriv_support smooth_zero smooth_deriv)
variable {c d : Point 2} {B C D A H J K R E M U V h : ℝ}

open Single (Panel Base Step)
open Source.Expansion (Schedule affine)

variable {n m k : ℕ} {s₀ : Schedule F.ν B}
    {a q l N P Z Y z r : ℝ} {f g : Point 2 → ℝ}

variable (p : Panel F w s₀ n m k a q l C J E K D N P H V U A)
include p

theorem point_change (hf : Base s₀ f) (hg : Base s₀ g) (he : Step f g r) :
    |F.mean f (F.point 0) - F.mean g (F.point 0)| ≤ (8*H+2*H^2)*r := by
  obtain ⟨v,hv,b,b',hb,hb',h⟩ := he
  have hp := zero_lt_one.trans_le p.control.unit
  rcases le_or_gt v (1/4) with hl|hl
  · have hh : v ∈ Icc (0:ℝ) (1/4) := ⟨hv.1,hl⟩
    have h₁ := p.control.point_change hf hb 0 hh
    have h₂ := p.control.point_change hg hb' 0 hh
    rw [show affine g b' v = affine f b v from h.symm] at h₂
    refine (abs_sub_le _ (F.mean (affine f b v) (F.point 0)) _).trans ?_
    rw [abs_sub_comm (F.mean f _)]
    exact ((add_le_add h₁ h₂).trans_eq (show H*H*v+H*H*v = (2*H^2)*v by ring)).trans (mul_le_mul
        (le_add_of_nonneg_left (by positivity)) hv.2 hv.1 (by positivity))
  refine (abs_sub ..).trans ((add_le_add (p.control.point hf.positive 0)
    (p.control.point hg.positive 0)).trans ?_)
  have hr := hl.le.trans hv.2
  have hj : 0 ≤ r := hv.1.trans hv.2
  linarith only [mul_le_mul_of_nonneg_left hr hp.le,
    mul_nonneg (sq_nonneg H) hj]

theorem point_pair (hf : Base s₀ f) (hg : Base s₀ g) (hr : 0 ≤ r)
    (he : Step f g (U*r)) :
    Pair r (H+(8*H+2*H^2)*U) (F.mean f (F.point 0)) (F.mean g (F.point 0)) := by
  have hp := zero_lt_one.trans_le p.control.unit
  have hu := p.scale
  refine Pair.bundle hr (p.control.point hf.positive 0) (p.control.point hg.positive 0)
    ?_ (by positivity)
  rw [mul_assoc (8*H+2*H^2)]
  exact point_change p hf hg he

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
