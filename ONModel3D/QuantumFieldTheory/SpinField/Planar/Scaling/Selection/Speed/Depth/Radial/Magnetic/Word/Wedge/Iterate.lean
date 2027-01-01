module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Induct by the number of retained coefficients. The zero-coefficient prefix has zero cost. A positive order may use a shorter logarithmic gap to absorb the preceding order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Filter Real Expense TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (thickness)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {ν : State} {L r d j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ : ℝ}

abbrev Costs (m j : ℕ) (p : Site) :=
  ∀ d : ℕ, Position m j d p → ℕ → ℝ

structure Iterates (ν : State) (L k : ℕ) (α M N W ε η : ℝ)
    (A : Costs m j p) : Prop where
  zero : ∀ d h, A d h 0 = 0
  advance : ∀ n ≤ k, ∀ d (h : Position m j d p) r (u : Position m j r p), 16*r ≤ d →
    let χ := 2 * (W * leg ν (height L d) / leg ν (r*width L))
    let X := exp (2*ε*j)*leg ν (r*width L)/leg ν L
    let E := (n+1:ℝ)*(M*N*Single.price ν α (r*width L) (height L d)*X)
    A d h (n+1) ≤ 2*(E*(χ*X)+(χ*X+E)*E) +
      10*A r u n + 128*((k:ℝ)+1)*η*exp (10*j)^2

def Falls (ν : State) (L n : ℕ) (b σ : ℝ) (A : Costs m j p) :=
  ∀ d (h : Position m j d p), exp (b*j) ≤ d →
    A d h n ≤ exp (-σ*j)*unit ν L d^2

theorem previous_term (a : Growth ν α C) (hτ : 8*θ ≤ τ)
    (hr : 0 < r) (hh : 16*r ≤ d) (hd : (d:ℝ) ≤ exp (2*θ*j)*r)
    {v : ℝ} (hv : v ≤ exp (-τ*j)*unit ν L r^2) :
    10*v ≤ 10*C^2*exp (-(τ/2)*j)*unit ν L d^2 := by
  have hi := pow_le_pow_left₀ (unit_pos a L r).le (unit_compare a hr hh hd L) 2
  have hx : exp (-τ*j) * exp (2*θ*j)^2 ≤ exp (-(τ/2)*j) := by
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg (α := ℝ) j)]
  refine (mul_le_mul_of_nonneg_left
    (hv.trans (mul_le_mul_of_nonneg_left hi (exp_pos _).le))
    (show (0:ℝ) ≤ 10 by norm_num)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (show 0 ≤ 10*C^2 by positivity)) (sq_nonneg _))
  ring

theorem combine {A B D U s t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hs : 2*σ ≤ s) (ht : 2*σ ≤ t) (hσ : 2*σ ≤ 4) (j : ℕ)
    (hh : A+B+D ≤ exp (σ*j)) :
    A*exp (-s*j)*U^2 + B*exp (-t*j)*U^2 + D*exp (-4*j)*U^2 ≤ exp (-σ*j)*U^2 := by
  have hf (w : ℝ) (hw : 2*σ ≤ w) : exp (-w*j) ≤ exp (-(2*σ)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw) (Nat.cast_nonneg _))
  rw [← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hf s hs) ha)
    (mul_le_mul_of_nonneg_left (hf t ht) hb))
      (mul_le_mul_of_nonneg_left (hf 4 hσ) hd)).trans ?_
  rw [← add_mul,← add_mul]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
