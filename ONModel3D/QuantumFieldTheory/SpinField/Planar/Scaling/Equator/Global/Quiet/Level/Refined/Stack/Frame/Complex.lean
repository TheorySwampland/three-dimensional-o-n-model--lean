module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pass from uniformly bounded Lipschitz curves in the plane to their
real coordinates, norms and inner products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Filter Real
open Bow.Fan (Steady)
open Latitude (widths)
open scoped RealInnerProductSpace

variable {ι : Type} {F : Filter ι} {f g : ι → ℝ → ℂ}

structure PlaneBound (F : Filter ι) (f : ι → ℝ → ℂ) : Prop where
  re : Bound F (fun i r => (f i r).re)
  im : Bound F (fun i r => (f i r).im)

namespace PlaneBound

theorem of_steady {c d : ℝ} (h : ∀ i, Steady c (f i)) (k : ∀ i, ∀ r ∈ widths, ‖f i r‖ ≤ d) :
    PlaneBound F f := by
  constructor
  · refine ⟨max 1 (max c d),le_max_left ..,Eventually.of_forall fun i => ⟨?_,?_⟩⟩
    · intro r hr
      exact (Complex.abs_re_le_norm _).trans ((k i r hr).trans
        ((le_max_right ..).trans (le_max_right ..)))
    intro r hr t ht
    rw [Real.dist_eq,← Complex.sub_re]
    have hm := h i r hr t ht
    rw [dist_eq_norm] at hm
    exact (Complex.abs_re_le_norm _).trans (hm.trans (mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans (le_max_right ..)) (abs_nonneg _)))
  refine ⟨max 1 (max c d),le_max_left ..,Eventually.of_forall fun i => ⟨?_,?_⟩⟩
  · intro r hr
    exact (Complex.abs_im_le_norm _).trans ((k i r hr).trans
      ((le_max_right ..).trans (le_max_right ..)))
  intro r hr t ht
  rw [Real.dist_eq,← Complex.sub_im]
  have hm := h i r hr t ht
  rw [dist_eq_norm] at hm
  exact (Complex.abs_im_le_norm _).trans (hm.trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_right ..)) (abs_nonneg _)))

theorem scale (h : PlaneBound F f) {x : ι → ℝ → ℝ} (a : Bound F x) :
    PlaneBound F (fun i r => x i r • f i r) := by
  constructor
  · simp only [Complex.smul_re,smul_eq_mul]
    exact a.mul h.re
  simp only [Complex.smul_im,smul_eq_mul]
  exact a.mul h.im

theorem square (h : PlaneBound F f) : Bound F (fun i r => ‖f i r‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact (h.re.mul h.re).add (h.im.mul h.im)

theorem dot (h : PlaneBound F f) (k : PlaneBound F g) :
    Bound F (fun i r => ⟪f i r,g i r⟫) := by
  refine ((h.re.mul k.re).add (h.im.mul k.im)).congr (Eventually.of_forall fun i r _ => ?_)
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply,RCLike.re_eq_complex_re]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

end PlaneBound

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
