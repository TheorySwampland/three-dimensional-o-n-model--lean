module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Open.Output
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The three separated readings give one estimate, uniform
in the output dimension and the successful branch. All three
use the same prior geometry and the same threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open

open Finset Filter Real UniqueCFT.Entropy Success
open Equator.Plane (layer)
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification (ampli)

def Controls {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (A D R M : VonNeumannAlgebra H) (C ε : ℝ) : Prop :=
  ∀ Y : H →L[ℂ] H, ‖Y‖ ≤ 1 → Y ∈ M.commutant →
    ∀ (d : ℕ) [NeZero d] (u : Device d H), u.val ∈ ampli (Fin d) A →
      score u (Y Ω) R - score u (Y Ω) D ≤ C * ‖Y Ω‖^2 + ε

structure Cover (n d l : ℕ) (A D R H : Finset Sweep.Site) where
  slice : Slice n A D R
  openGap : Collar.Covered n d l ∅ (A ∪ slice.K) slice.L H
  endGap : Collar.Covered n d l slice.Y slice.E (A ∪ slice.U) H
  midGap : Collar.Covered n d l slice.Y slice.M (layer n \ (slice.Y ∪ R)) H

theorem control (d : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n l : ℕ} {A B R H : Finset Sweep.Site}
      (g : Cover n d l A B R H), ∀ t L : ℝ, 1 ≤ t → D*(1+(l:ℝ))+L ≤ t^2 →
      ∀ᶠ k : ℕ in atTop, Controls (vacuum n k) (part k g.slice.a)
        (part k g.slice.d) (part k g.slice.r) (part k g.openGap.area)
        (C*t^3) (C*exp (-L)) := by
  obtain ⟨C,D,hC,hD,h⟩ := Collar.uniform d
  refine ⟨3*C,D,by positivity,hD,?_⟩
  intro n l A B R H g t L ht hL
  filter_upwards [h g.openGap t L ht hL,h g.endGap t L ht hL,h g.midGap t L ht hL]
    with k hi hj hm
  intro Y hY hy i hne u hu
  have h₁ := hi Y hY hy
  rw [Collar.ordinary] at h₁
  have h₂ := hj Y hY hy
  have h₃ := hm Y hY hy
  refine (g.slice.output hu (Y (vacuum n k))).trans ?_
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open
end
