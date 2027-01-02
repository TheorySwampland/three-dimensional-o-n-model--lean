module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Estimate.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the uniform transfer error separate from the one-arm normalization throughout the finite-order recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate

open Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open Expense (Position)
open Wedge (unit)
open scoped Classical Topology

variable {ν : State} {L r d l j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ t : ℝ}

variable {R : ℕ} {B E : ℝ}

abbrev Reading (l R : ℕ) := ∀ d : ℕ, 16*l ≤ d → d ≤ R → ℕ → ℝ

structure Sequence (ν : State) (α : ℝ) (L l R k : ℕ) (M N W B E : ℝ)
    (A : Reading l R) : Prop where
  zero : ∀ d h h', A d h h' 0 = 0
  step : ∀ n ≤ k, ∀ d hd hR r hr, 16*r ≤ d → ∀ h' : r ≤ R,
    A d hd hR (n+1) ≤
      B^2*main ν L n r d α M N W + 10*A r hr h' n + E

theorem combine {s a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hx : 2*s ≤ x) (hy : 2*s ≤ y) (he : a+b ≤ exp (s*t)) (z : ℝ) :
    a*exp (-x*t)*z^2 + b*exp (-y*t)*z^2 ≤ exp (-s*t)*z^2 := by
  have h (w : ℝ) (hw : 2*s ≤ w) : exp (-w*t) ≤ exp (-(2*s)*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw) ht)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (add_le_add (mul_le_mul_of_nonneg_left (h x hx) ha)
    (mul_le_mul_of_nonneg_left (h y hy) hb)).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem sum_step {a b c x y z : ℝ} (hE : 0 ≤ E)
    (ha : a ≤ x) (hb : 10*b ≤ y) (h : x+y ≤ z)
    (hc : c ≤ B^2*a + 10*(B^2*b+11^n*E) + E) :
    c ≤ B^2*z + 11^(n+1)*E := by
  have h₁ := mul_le_mul_of_nonneg_left ((add_le_add ha hb).trans h) (sq_nonneg B)
  have h₂ := le_mul_of_one_le_left hE (show (1:ℝ) ≤ 11^n from one_le_pow₀ (by norm_num))
  rw [pow_succ (11:ℝ) n]
  linarith only [hc,h₁,h₂]

def Falls (ν : State) (n : ℕ) (α M N W b σ t : ℝ) (k : ℕ) :=
  ∀ {l R L j m : ℕ} {p : Site} {B E : ℝ} {A : Reading l R},
    0 ≤ E → 0 < l → (∀ d, l ≤ d → d ≤ R → Position m j d p) →
    Sequence ν α L l R k M N W B E A →
    ∀ (d : ℕ) (hl : 16*l ≤ d) (hR : d ≤ R), exp (b*t)*l ≤ d →
      A d hl hR n ≤ B^2*(exp (-σ*t)*unit ν L d^2) + 11^n*E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate
end
