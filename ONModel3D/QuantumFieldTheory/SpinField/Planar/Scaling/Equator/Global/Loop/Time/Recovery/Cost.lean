module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Calm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided integral estimate on every translated interval.
The table is fixed before the translation tends to infinity. The
functions need not have a pointwise sign. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real
open scoped Topology

structure Cost (t : ℕ → ℝ) (γ : ℝ) (F : ℕ → ℝ → ℝ) : Prop where
  regular : ∀ᶠ j in atTop, ∀ a b, IntervalIntegrable (F j) volume a b
  upper : ∀ a b : ℝ, a ≤ b → ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
    (∫ s in a..b, F j (t i+s)) ≤ C * exp (-γ*j)

namespace Cost

variable {t : ℕ → ℝ} {γ c : ℝ} {F G : ℕ → ℝ → ℝ}

theorem shifted (h : Cost t γ F) :
    ∀ᶠ j in atTop, ∀ u a b : ℝ, IntervalIntegrable (fun s => F j (u+s)) volume a b := by
  filter_upwards [h.regular] with j hj u a b
  simpa only [add_sub_cancel_left] using (hj (u+a) (u+b)).comp_add_left u

theorem add (h : Cost t γ F) (h' : Cost t γ G) :
    Cost t γ (fun j s => F j s + G j s) := by
  constructor
  · filter_upwards [h.regular,h'.regular] with j hj hj' a b
    exact (hj a b).add (hj' a b)
  intro a b hab
  obtain ⟨C,hC,hc⟩ := h.upper a b hab
  obtain ⟨D,hD,hd⟩ := h'.upper a b hab
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,h.shifted,h'.shifted] with j hj hj' hi hi'
  filter_upwards [hj,hj'] with i hv hv'
  rw [intervalIntegral.integral_add (hi _ _ _) (hi' _ _ _),add_mul]
  exact add_le_add hv hv'

theorem scale (h : Cost t γ F) (hc : 0 ≤ c) : Cost t γ (fun j s => c * F j s) := by
  constructor
  · filter_upwards [h.regular] with j hj a b
    exact (hj a b).const_mul c
  intro a b hab
  obtain ⟨C,hC,hh⟩ := h.upper a b hab
  refine ⟨c*C,by positivity,?_⟩
  filter_upwards [hh] with j hj
  filter_upwards [hj] with i hi
  rw [intervalIntegral.integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi hc

theorem rate (t : ℕ → ℝ) (γ : ℝ) (hc : 0 ≤ c) :
    Cost t γ (fun j _ => c * exp (-γ*j)) := by
  refine ⟨.of_forall fun _ _ _ => intervalIntegrable_const,fun a b hab => ?_⟩
  refine ⟨(b-a)*c,mul_nonneg (sub_nonneg.mpr hab) hc,.of_forall fun j => .of_forall fun i => ?_⟩
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_assoc]

theorem mono (h : Cost t γ G)
    (hi : ∀ᶠ j in atTop, ∀ a b, IntervalIntegrable (F j) volume a b)
    (he : ∀ᶠ j in atTop, ∀ s, F j s ≤ G j s) : Cost t γ F := by
  refine ⟨hi,fun a b hab => ?_⟩
  obtain ⟨C,hC,hh⟩ := h.upper a b hab
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,he,hi,h.shifted] with j hj hj' hi' hi''
  filter_upwards [hj] with i hu
  have hf : IntervalIntegrable (fun s => F j (t i+s)) volume a b := by
    simpa only [add_sub_cancel_left] using (hi' (t i+a) (t i+b)).comp_add_left (t i)
  exact (intervalIntegral.integral_mono_on hab hf (hi'' _ _ _) fun _ _ => hj' _).trans hu

end Cost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
