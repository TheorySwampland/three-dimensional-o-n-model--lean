module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous bounds on the five scalar factors in
the diagonal mass. Only the coefficient of the removed field
depends on the hole size. -/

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
variable {c d : Point 2} {B C D A H J K R E M U V : ℝ}

open Single (Panel Base Step)
open Source.Expansion (Schedule affine)

variable {n m k : ℕ} {s₀ : Schedule F.ν B}
    {a q l N P Z Y z r : ℝ} {f g : Point 2 → ℝ}

def paired (x y : ℝ) := x*y+x*y

def cost (B H U D S Y Z : ℝ) :=
  let field := B+U
  let drift := Y+Y*U
  let gain := Z+Z*U
  let counter := D*S+Z*U
  let point := H+(8*H+2*H^2)*U
  paired (paired drift field + paired counter (paired gain field)) point

variable (p : Panel F w s₀ n m k a q l C J E K D N P H V U A)
    (h : Facts F w t s c s₀ V U)

include h

theorem field_pair (hu : 0 ≤ U) :
    Pair (distance c) (B+U) (Single.field F w t s c 0) (Single.field F w t s 0 0) :=
  Pair.bundle (by unfold distance; positivity)
    (by rw [abs_of_nonneg (h.left.positive.range 0).1]; exact (h.left.positive.range 0).2)
    (by rw [abs_of_nonneg (h.right.positive.range 0).1]; exact (h.right.positive.range 0).2)
    (step_field h.common _) hu

variable {S : ℝ}

theorem length_pair {g : ℝ → ℝ} (hu : 0 ≤ U) (hy : 1 ≤ Y)
    (hg : ∀ t, |g t| ≤ Y) (hd : ∀ t t', |g t - g t'| ≤ Y*|t-t'|) :
    Pair (distance c) (Y+Y*U) (g (F.t+Single.length t s c 0))
      (g (F.t+Single.length t s 0 0)) := by
  have hp := zero_le_one.trans hy
  refine Pair.bundle (by unfold distance; positivity) (hg _) (hg _) ?_ (mul_nonneg hp hu)
  refine (hd _ _).trans ?_
  rw [add_sub_add_left_eq_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left h.radius hp

include p

theorem counter_pair (hs : a ≤ S) (hd : 0 ≤ D) (hb : Optics.Constants F.ν Z) :
    Pair (distance c) (D*S+Z*U) (F.correction w.u 0 (Single.length t s c))
      (F.correction w.u 0 (Single.length t s 0)) := by
  have hz := zero_le_one.trans hb.price.1
  refine Pair.bundle (by unfold distance; positivity)
    ((p.counts _ h.first).2.trans (mul_le_mul_of_nonneg_left hs hd))
    ((p.counts _ h.last).2.trans (mul_le_mul_of_nonneg_left hs hd))
    ?_ (mul_nonneg hz p.scale)
  simp only [Frame.correction,Frame.position_zero,sub_sub_sub_cancel_left]
  have hh := hb.change (F.t+Single.length t s c 0) (F.t+Single.length t s 0 0)
  rw [add_sub_add_left_eq_sub] at hh
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left h.radius hz)

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
