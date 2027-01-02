module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Select a common physical system and use it throughout the band and for the final measured exchange. -/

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

open Lag.Band (Sharp Tested Matched)
open Real (exp)
variable {γ σ ε : ℝ} {S : I → System Ω κ} {X : I → Ω → Direction}

def ExchangeAt (S : System Ω κ) (X : Ω → Direction)
    (A : κ → Bool → ℕ → ℝ) (n k j : ℕ) (B R ρ γ σ ε : ℝ) : Prop :=
  ∀ z : κ, ∃ f g : Ω → Direction,
    Sharp S X (f-g) B R n k j ρ γ σ ε ∧
    |A z true k - coeff k (observed S B R f X n)| ≤ exp (-1*j) ∧
    |A z false k - coeff k (observed S B R g X n)| ≤ exp (-1*j)

def Both (Ω : Type) [Fintype Ω] (A : Fin (n+1) → κ → Bool → ℕ → ℝ)
    (k j : ℕ) (B R ρ U Z γ σ ε : ℝ) (high : Prop) : Prop :=
  ∃ (S : System Ω κ) (X : Ω → Direction),
    Presented S X A k B R ρ U Z ∧
    (high → ExchangeAt S X (A (Fin.last n)) n k j B R ρ γ σ ε)

omit [Fintype I] [Fintype Y] in
theorem together (h : ∀ u, ExchangeAt (S u) (X u) (A u (Fin.last n)) n k j B R ρ γ σ ε)
    (y : Y → I) (z : κ) :
    Tested S X B R n k j ρ γ σ ε (fun u q => A u (Fin.last n) z q k) y :=
  fun m => h (y m) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
