module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Record the two measurements on one fixed arm and isolate the true coarse-cell average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Filter Finset WordJet PowerSeries
open Lag (Terminal observed)
open scoped Classical

variable {Ω κ I Y : Type} [Fintype Ω] [Fintype κ] [Fintype I] [Fintype Y]
    {n k j : ℕ} {ρ B R U Z δ : ℝ}
    {v v' : ℕ → κ → ℕ → ℝ} {t : Fin (n+1) → ℕ}
    {A : I → Fin (n+1) → κ → Bool → ℕ → ℝ} {y : Y → I}

def Presented (S : System Ω κ) (X : Ω → Direction)
    (A : Fin (n+1) → κ → Bool → ℕ → ℝ) (k : ℕ) (B R ρ U Z : ℝ) : Prop :=
  ∀ q : Fin (n+1), ∀ z : κ, ∀ b : Bool, ∃ O : Ω → Direction, ∀ o ≤ k,
    Terminal S B R (S.outside q z - O) X q o ρ U U Z 0 ∧
    |A q z b o - coeff o (observed S B R O X q)| ≤ 1/2

def Pairing (A : I → Fin (n+1) → κ → Bool → ℕ → ℝ) (k : ℕ)
    (v v' : ℕ → κ → ℕ → ℝ) (t : Fin (n+1) → ℕ) (y : Y → I) : Prop :=
  ∀ q : Fin (n+1), ∀ z : κ, ∀ o ≤ k,
    (∀ u, |v (t q) z o - A u q z true o| ≤ 1/2) ∧
    |(∑ m, A (y m) q z false o) - Fintype.card Y * v' (t q) z o| ≤
      Fintype.card Y * (1/2:ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
