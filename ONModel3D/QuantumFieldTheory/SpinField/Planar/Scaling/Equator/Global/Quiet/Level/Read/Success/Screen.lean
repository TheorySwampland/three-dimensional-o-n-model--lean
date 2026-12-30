module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For each fixed spatial lattice, all sufficiently fine
digit tables obey the same branch estimate simultaneously for
every contraction supported beyond the two collars. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success.Gate

open Filter Real
open Slit (Moment)
open Equator.Prior (flat)
open Equator.Prior.Sheet (gain)
open Equator.Plane (sample)
open UniqueCFT.Entropy

variable {n : ℕ} {Z P Q : Finset Sweep.Site} {g : Gate n Z P Q} {A D L t : ℝ}

structure Cost (g : Gate n Z P Q) (A D : ℝ) : Prop where
  scalar : Moment (sample n).toMeasure (gain n (flat Z) (flat g.C) (flat g.D)) A (exp D)
  inner : PairCost n (Z ∪ g.C) P g.E g.T A D
  outer : PairCost n (Z ∪ g.D) g.W g.F g.U A D

def price (A : ℝ) : ℝ := 4000 * (A+1)

theorem Cost.screen (h : g.Cost A D) (hD : 0 ≤ D) (ht : 1 ≤ t) (hL : D+L ≤ t^2) :
    ∀ᶠ k : ℕ in atTop, ∀ Y : Space n k →L[ℂ] Space n k, ‖Y‖ ≤ 1 → Y ∈ (part k g.room).commutant →
      reading g.base g.first g.last (Y (vacuum n k)) ≤
        price A * (t^3 * ‖Y (vacuum n k)‖^2 + exp (-L)) := by
  have ha := h.scalar.pos
  have ht' := zero_lt_one.trans_le ht
  let V := 2*((A+1)*(4*t)^3)
  have hv : 2*(A*(4*t)^3) ≤ V := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) zero_le_two
  have h₀ : 0 ≤ V := by unfold V; positivity
  have h₁ : g.scalar V ≤ A * exp (-L) :=
    excess_pay h.scalar ht hL ((le_mul_of_one_le_left (by positivity) one_le_two).trans hv)
  have h₂ : g.inside V ≤ 2*(A * exp (-L)) := h.inner.pay g.inner ht hL hv
  have h₃ : g.outside V ≤ 2*(A * exp (-L)) := h.outer.pay g.outer ht hL hv
  have h₄ : exp (-V) ≤ exp (-L) := by
    apply exp_le_exp.mpr
    unfold V
    linarith only [hD,hL,pow_le_pow_right₀ ht (show 2 ≤ 3 by decide),
      mul_pos ha (pow_pos ht' 3),sq_nonneg t]
  filter_upwards [(error_limit n P).eventually_le_const (exp_pos (-L)),
    (error_limit n g.W).eventually_le_const (exp_pos (-L)),
    (wiggle_limit n).eventually_le_const zero_lt_one] with k hk hw hu
  intro Y hY hy
  have hc : 30*V + wiggle n k + 3*exp (-V) ≤ price A * t^3 := by
    unfold V price
    have he := exp_le_one_iff.mpr (neg_nonpos.mpr h₀)
    unfold V at he
    linarith only [hu,he,one_le_pow₀ ht (n := 3),mul_pos ha (pow_pos ht' 3)]
  have hp : 50*exp (-V) + 2*error n k P + error n k g.W +
      g.scalar V + 32*g.inside V + 16*g.outside V ≤ price A * exp (-L) := by
    unfold price
    linarith only [h₁,h₂,h₃,h₄,hk,hw,mul_pos ha (exp_pos (-L)),exp_pos (-L)]
  linarith only [g.bound hY hy h₀,mul_le_mul_of_nonneg_left hc (sq_nonneg ‖Y (vacuum n k)‖),hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success.Gate
end
