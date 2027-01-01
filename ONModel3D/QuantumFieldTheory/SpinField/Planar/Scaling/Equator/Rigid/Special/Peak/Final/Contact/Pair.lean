module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Drift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra for paired contact values, with the same
increment in every factor. -/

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

structure Pair (r K a b : ℝ) : Prop where
  left : |a| ≤ K
  right : |b| ≤ K
  change : |a-b| ≤ K*r

variable {a b p q r : ℝ}

namespace Pair

theorem nonnegative (h : Pair r K a b) : 0 ≤ K := (abs_nonneg _).trans h.left

theorem mul (h : Pair r K a b) (g : Pair r H p q) : Pair r (K*H+K*H) (a*p) (b*q) := by
  have hl : K*H ≤ K*H + K*H := le_add_of_nonneg_right (mul_nonneg h.nonnegative g.nonnegative)
  refine ⟨?_,?_,Optics.product h.left g.right g.change h.change⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) h.nonnegative).trans hl
  rw [abs_mul]
  exact (mul_le_mul h.right g.right (abs_nonneg _) h.nonnegative).trans hl

theorem add (h : Pair r K a b) (g : Pair r H p q) : Pair r (K+H) (a+p) (b+q) := by
  refine ⟨(abs_add_le ..).trans (add_le_add h.left g.left),
    (abs_add_le ..).trans (add_le_add h.right g.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add h.change g.change)

theorem neg (h : Pair r K a b) : Pair r K (-a) (-b) :=
  ⟨(abs_neg _).trans_le h.left,(abs_neg _).trans_le h.right,
    by rw [neg_sub_neg,abs_sub_comm]; exact h.change⟩

theorem bundle (hr : 0 ≤ r) (h₀ : |a| ≤ K) (h₁ : |b| ≤ K) (h₂ : |a-b| ≤ H*r)
    (hh : 0 ≤ H) : Pair r (K+H) a b :=
  ⟨h₀.trans (le_add_of_nonneg_right hh),h₁.trans (le_add_of_nonneg_right hh),
    h₂.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left ((abs_nonneg _).trans h₀)) hr)⟩

end Pair

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
