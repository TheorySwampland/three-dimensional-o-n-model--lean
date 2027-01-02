module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Pass all indices, child positions and both endpoint readings to one lag trial. -/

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

open Network Lag.Band

variable [Nonempty Y] {i : ℕ} {F : Flow.Frame κ} {p : Lag.Band.Field κ}

def Compatible (A : I → Fin (n+1) → κ → Bool → ℕ → ℝ) (F : Flow.Frame κ)
    (p : Lag.Band.Field κ) (j i k : ℕ) (y : Y → I) : Prop :=
  Pairing A k (p j) (p (j-1)) (rung F i n) y ∧
  (4*i+1 ≤ j → ∀ z : κ, Matched (fun u b => A u (Fin.last n) z b k) y
    (p j i z k) (p (j-1) i z k) (exp (-1*j)))

theorem trial (hp : Compatible A F p j i k y)
    (hu : ∀ u, Both Ω (A u) k j B R ρ U Z γ σ ε (4*i+1 ≤ j))
    (hd : Debit κ j n k δ ρ U U 1 1 Z 0) :
    Trial F p j i n k δ ρ γ σ ε := by
  choose T W hw using hu
  refine ⟨Ω,I,Y,inferInstance,inferInstance,inferInstance,inferInstance,T,W,B,R,y,
    hp.1.measure (S := T) (X := W) (fun u => (hw u).1) hd,?_⟩
  intro hi z
  exact ⟨_,together (fun u => (hw u).2 hi) y z,hp.2 hi z⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
