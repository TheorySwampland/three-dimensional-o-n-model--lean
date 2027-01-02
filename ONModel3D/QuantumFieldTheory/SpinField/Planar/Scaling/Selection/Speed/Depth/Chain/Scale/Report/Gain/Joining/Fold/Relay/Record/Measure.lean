module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose one system per child and present the two raw comparisons on the entire finite band. -/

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

omit [Fintype I] in
theorem Pairing.measure (hp : Pairing A k v v' t y)
    {S : I → System Ω κ} {X : I → Ω → Direction}
    (h : ∀ u, Presented (S u) (X u) (A u) k B R ρ U Z)
    (hd : Lag.Band.Debit κ j n k δ ρ U U 1 1 Z 0) :
    Lag.Band.Measures S B R X v v' t j k δ y := by
  intro q z
  choose f hf using fun u => h u q z true
  choose g hg using fun u => h u q z false
  refine ⟨f,g,?_⟩
  intro o ho
  obtain ⟨hv,hm⟩ := hp q z o ho
  refine ⟨ρ,U,U,1,1,Z,0,hd,fun u => (hf u o ho).1,
    fun m => (hg (y m) o ho).1,fun u => point_price (hv u) (hf u o ho).2,?_⟩
  exact half_price (fun m => A (y m) q z false o) _ (v' (t q) z o)
    (fun m => (hg (y m) o ho).2) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
