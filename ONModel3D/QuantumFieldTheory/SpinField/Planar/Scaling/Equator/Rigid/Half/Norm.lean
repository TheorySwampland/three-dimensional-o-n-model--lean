module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strip comparison directly in terms of the two excess square
norms. Folding the lower edge removes its linear term at the center.
The constant center norm on the opposite edge integrates to itself. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half

open Complex Filter MeasureTheory Set Strip Projection.Axis
open scoped Real InnerProductSpace

variable {f g : ℝ → ℝ}

structure Excess (f g : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  bottom : ContinuousOn f (Icc (-1) 1)
  center : ContDiffAt ℝ 2 f 0
  top : ContinuousOn g (Icc 0 1)
  left : g 0 = f 1
  right : g 1 = f (-1)

variable (h : Excess f g)
include h

theorem Excess.split (x : ℝ) : f x = deriv f 0 * x + x^2 * remainder f x := by
  rw [remainder_eq, h.zero]
  ring

theorem Excess.matched (a : ℝ) :
    Matched a (deriv f 0) (remainder f) (fun r => a + g r) := by
  refine ⟨remainder_continuous h.bottom h.center, continuousOn_const.add h.top, ?_, ?_⟩
  · rw [h.left, h.split 1]
    ring
  rw [h.right, h.split (-1)]
  ring

theorem Excess.diameter : IntegrableOn (folded f) (Ioo 0 1) :=
  integrable_folded (remainder_continuous h.bottom h.center) h.split

theorem Excess.arc : IntegrableOn g (Ioo 0 1) :=
  (h.top.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem Excess.cost (a : ℝ) :
    Strip.cost (remainder f) (fun r => a + g r) = a + totalCost f g := by
  have hi : IntegrableOn (fun _ : ℝ => a) (Ioo 0 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [totalCost_eq (remainder_continuous h.bottom h.center) h.split, Strip.cost, Strip.cost,
    integral_add hi h.arc, setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
  simp only [sub_zero, one_smul]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : ClosedSubmodule ℝ E} {X : ℂ → E} {V : E}

theorem Excess.lower (he : Endpoint A (X 0)) (hb : Bounded X) (hx : ∀ t : ℝ, X t ∈ A)
    (hd : HasDerivAt (fun t : ℝ => X t) V 0)
    (hl : ∀ t : ℝ, ‖X t‖ ^ 2 ≤ ‖X 0‖ ^ 2 + f (base t))
    (hu : ∀ t : ℝ, ‖X (t + π * I)‖ ^ 2 ≤ ‖X 0‖ ^ 2 + g (ratio t)) :
    (⟪X 0, V⟫_ℂ).im - totalCost f g / (2*π) ≤ form A (X 0) := by
  have h₁ (t : ℝ) : ‖X t‖ ^ 2 ≤ ‖X 0‖ ^ 2 + deriv f 0 * base t + base t ^ 2 * remainder f (base t) := by
    rw [add_assoc, ← h.split]
    exact hl t
  have ht := Half.lower he hb hx hd (h.matched _) h₁ hu
  rw [h.cost, sub_add_cancel_left, neg_div, ← sub_eq_add_neg] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half
