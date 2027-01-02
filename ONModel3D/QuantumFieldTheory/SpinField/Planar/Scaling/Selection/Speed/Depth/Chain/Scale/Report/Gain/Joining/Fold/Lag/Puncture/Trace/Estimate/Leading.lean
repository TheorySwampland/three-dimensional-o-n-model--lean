module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Express the surviving mode in units of the input moment. The one-arm comparison is applied at the true depth with the relative logarithmic length. -/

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

def main (ν : State) (L n r d : ℕ) (α M N W : ℝ) :=
  let χ := 2*(W*leg ν (height L d)/leg ν (r*width L))
  let X := unit ν L r
  let E := (n+1:ℝ)*(M*N*Single.price ν α (r*width L) (height L d)*X)
  2*(E*(χ*X)+(χ*X+E)*E)

theorem scaled (ν : State) (L n r d : ℕ) (α M N W A : ℝ) :
    let χ := 2*(W*leg ν (height L d)/leg ν (width L*r))
    let X := A*unit ν L r
    let E := (n+1:ℝ)*(M*N*Single.price ν α (width L*r) (height L d)*X)
    2*(E*(χ*(M*X))+(χ*(M*X)+E)*E) = A^2 * main ν L n r d α M N (M*W) := by
  dsimp only [main]
  rw [Nat.mul_comm (width L) r]
  ring

theorem leading (a : Growth ν α C) (h : Position m j d p)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hW : 0 ≤ W) (hk : n ≤ k)
    (hθ : 0 < θ) (ht : 0 < t) (hs : 32*exp (θ*t)*r ≤ d) (L : ℕ) :
    main ν L n r d α M N W ≤
      Wedge.price M N W C k * exp (-(α*θ/2)*t)*unit ν L d^2 := by
  have hj : 0 < (j:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 25) (width_pos m)) h.large)
  let u := θ*t/j
  have hu : 0 < u := by unfold u; positivity
  have h₁ : u*j = θ*t := div_mul_cancel₀ _ hj.ne'
  have h₂ : -(α*u/2)*j = -(α*θ/2)*t := by
    rw [show -(α*u/2)*j = -(α*(u*j)/2) by ring,h₁]
    ring
  have he : 8*(0:ℝ) ≤ α*u := by rw [mul_zero]; exact (mul_pos a.pos hu).le
  have hh := Wedge.leading a h hM hN hW hk hu (r := r) (by rw [h₁]; exact hs) he L
  simpa only [h₂,mul_zero,zero_mul,exp_zero,one_mul,main,unit] using hh

theorem prior (a : Growth ν α C) (hτ : 8*θ ≤ τ)
    (hr : 0 < r) (hh : 16*r ≤ d) (hd : (d:ℝ) ≤ exp (2*θ*t)*r)
    (ht : 0 ≤ t) (L : ℕ) :
    10*(exp (-τ*t)*unit ν L r^2) ≤ 10*C^2*exp (-(τ/2)*t)*unit ν L d^2 := by
  have H := Wedge.previous_term (j := 1) (θ := θ*t) (τ := τ*t) a
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hτ ht) hr hh
    (by rw [Nat.cast_one,mul_one,← mul_assoc]; exact hd)
    (L := L) le_rfl
  simpa only [Nat.cast_one,mul_one,neg_mul,show τ*t/2 = τ/2*t by ring] using H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate
end
