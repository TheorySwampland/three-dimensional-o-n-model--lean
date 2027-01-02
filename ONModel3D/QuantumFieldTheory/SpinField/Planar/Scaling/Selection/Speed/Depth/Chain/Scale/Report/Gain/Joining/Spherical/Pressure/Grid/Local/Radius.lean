module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Triple
import Mathlib.Tactic.Ring

/-! Spend one exponential factor per derivative. The bound for the first
derivative keeps a further factor for the spatial conjugation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I}
    {f : (I → U) → W} {D : (I → U) → (I → U) →L[ℝ] W}

open Filter
open scoped Topology

def reduce (ξ₀ : ℝ) := ξ₀ / exp 1

theorem reduce_pos (hl : 0 < ξ₀) : 0 < reduce ξ₀ := div_pos hl (Real.exp_pos _)

theorem reduce_le (hl : 0 < ξ₀) : reduce ξ₀ ≤ ξ₀ :=
  div_le_self hl.le (Real.one_le_exp zero_le_one)

theorem absorb (hl : 0 < ξ₀) (n : ℕ) :
    (n:ℝ)*reduce ξ₀^n ≤ ξ₀^n := by
  rw [reduce,div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos (Real.exp_pos _) _),mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl.le _)
  rw [← Real.exp_natCast_mul,mul_one]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

def Controlled (s : Finset I) (f : (I → U) → W) (ξ₀ r B : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ ξ₀ ^ s.card * B

omit [DecidableEq I] [NormedSpace ℝ W] [NormedSpace ℝ U] in
theorem Controlled.relax (h : Controlled s f (reduce ξ₀) r B)
    (hl : 0 < ξ₀) (hb : 0 ≤ B) : Controlled s f ξ₀ r B :=
  fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (reduce_pos hl).le (reduce_le hl) _) hb)

theorem Controlled.step (h : Controlled s f (reduce ξ₀) (r+R) B)
    (hf : Separate f) (hs : Depends s f) (hd : ∀ x, HasFDerivAt f (D x) x)
    (hr : 0 < R) (hl : 0 < ξ₀) (hb : 0 ≤ B) : Controlled s D ξ₀ r (2*B/R) := by
  intro x hx
  have hp := reduce_pos hl
  refine (bounded hf hs hd hr (by positivity) h x hx).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (absorb hl s.card) (by positivity : 0 ≤ 2*B/R))
  ring

theorem Controlled.variation (h : Controlled s f (reduce ξ₀) (r+R) B)
    (hf : Separate f) (hs : Depends s f) (hd : Differentiable ℝ f)
    (hr : 0 < R) (hl : 0 < ξ₀) (hb : 0 ≤ B) :
    ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖f x - f y‖ ≤ ξ₀ ^ s.card * (2*B/R) * ‖x-y‖ := by
  intro x hx y hy
  have hv (z : I → U) : z ∈ Metric.closedBall (0 : I → U) r ↔ ‖z‖ ≤ r := by simp
  have hD := h.step hf hs (fun z => (hd z).hasFDerivAt) hr hl hb
  exact (convex_closedBall (0 : I → U) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => hD z ((hv z).mp hz)) ((hv y).mpr hy) ((hv x).mpr hx)

variable (p : Triple f)

theorem Controlled.high (h : Controlled s f (reduce (reduce (reduce ξ₀))) (R+R+R+R+R) B)
    (hf : Separate f) (hs : Depends s f) (hr : 0 < R) (hl : 0 < ξ₀) (hb : 0 ≤ B) :
    Controlled s p.A ξ₀ (R+R) (2*(2*B/R)/R) ∧
    ∀ x, ‖x‖ ≤ R+R → ∀ y, ‖y‖ ≤ R+R →
      ‖p.A x - p.A y‖ ≤ ξ₀ ^ s.card * (2*(2*(2*B/R)/R)/R) * ‖x-y‖ := by
  have h₁ := h.step hf hs p.first hr (reduce_pos (reduce_pos hl)) hb
  have ha := hf.derivative p.first
  have hd := hs.derivative p.first
  have h₂ := h₁.step ha hd p.second hr (reduce_pos hl) (by positivity)
  exact ⟨fun x hx => h₂.relax hl (by positivity) x
    (hx.trans (le_add_of_nonneg_right hr.le)),
    h₂.variation (ha.derivative p.second) (hd.derivative p.second) p.third hr hl (by positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
