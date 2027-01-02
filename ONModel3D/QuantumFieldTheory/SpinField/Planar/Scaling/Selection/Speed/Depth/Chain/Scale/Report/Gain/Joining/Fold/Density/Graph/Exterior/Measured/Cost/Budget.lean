module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Term
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Select the cutoff after the desired power, with one common allowance for all matrix entries and both discarded shell intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}
    {b : Book κ} {g : Sphere}
    {L : Space Direction →ₗ[Direction] Direction} {G : Sphere → Matrix κ κ Direction}
    {U : Sphere → Space Direction →ₗ[Direction] Direction}


open Meet (window PositiveScale depth)

structure Budget (κ : Type) [Fintype κ] (δ A R w : ℝ) (T : ℕ) : Prop where
  room : Room κ T A
  affordable : Affordable κ δ T
  first : exp (3*A+ -R*A)+exp (6*A+(2*A+ -R*A))+exp (A+A+3*A-δ/2*T) ≤ w
  last : exp (A+A+A-δ/2*T)+exp (6*A+ -R*A) ≤ w

theorem price {M W : ℝ} (hA : 1 ≤ A) (hp : exp (-M*A) ≤ W)
    (hu : exp (5*A-δ/2*T) ≤ exp (-(M+2)*A)) :
    let R := M+10
    (exp (3*A+ -R*A)+exp (6*A+(2*A+ -R*A))+exp (A+A+3*A-δ/2*T) ≤ W) ∧
    exp (A+A+A-δ/2*T)+exp (6*A+ -R*A) ≤ W := by
  intro R
  have hs : 3*exp (-(M+2)*A) ≤ W := by
    have he : 3 ≤ exp (2*A) := le_trans (by linarith) (Real.add_one_le_exp _)
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,show 2*A+ -(M+2)*A = -M*A by ring]
    exact hp
  have h₁ : exp (3*A+ -R*A) ≤ exp (-(M+2)*A) := by
    rw [Real.exp_le_exp]; unfold R; linarith
  have h₂ : exp (6*A+(2*A+ -R*A)) ≤ exp (-(M+2)*A) := by
    rw [Real.exp_le_exp]; unfold R; linarith
  have h₃ : exp (6*A+ -R*A) ≤ exp (-(M+2)*A) := by
    rw [Real.exp_le_exp]; unfold R; linarith
  have h₄ : exp (A+A+3*A-δ/2*T) ≤ exp (-(M+2)*A) := by
    rw [show A+A+3*A = 5*A by ring]
    exact hu
  have h₅ : exp (A+A+A-δ/2*T) ≤ exp (-(M+2)*A) :=
    le_trans (Real.exp_le_exp.mpr (by linarith only [hA])) hu
  exact ⟨by linarith only [h₁,h₂,h₄,hs],by linarith only [h₃,h₅,hs,Real.exp_pos (-(M+2)*A)]⟩

variable {l : Filter ℕ} {w : ℕ → ℝ}

theorem budget (κ : Type) [Fintype κ] (hw : PositiveScale l w) (hδ : 0 < δ) (M : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ s in l,
      Budget κ δ (window w s) (M+10) (w s^M) (depth w B s) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (affordable κ hδ)
  filter_upwards [target hw hδ 5 (M+2),eventually_ge_atTop N] with B hb hn
  filter_upwards [hw.large,hb,refund hw M,short hw one_pos 1 zero_le_one B,
    fixed hw one_pos (Fintype.card κ)] with s hs hh he hu hv
  rw [one_mul,one_mul] at hu
  rw [one_mul] at hv
  have ht : (B:ℝ) ≤ depth w B s :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hs).trans (Meet.lower_depth ..)
  exact ⟨⟨hu,hv⟩,hN _ (hn.trans (Nat.cast_le.mp ht)),(price hs he hh).1,(price hs he hh).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
