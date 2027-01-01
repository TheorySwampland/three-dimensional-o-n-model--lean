module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Allowance

/-! State the centered estimate on the original unit ball before changing the interpolation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset Filter Real Reference Meet
open Meet.Weight (actual)
open Meet.Taylor (table)
open Shift.Scale (panel)
open Recovery.Letter (Word)
open Actual.Jet (Fields Laws)
open Meet.Reading (positive)
open WordJet
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {hκ : 0 < κ} {hq : ∀ s i, Lower (q s i) κ}
    {Y : Fields X q} {R S : ℕ → ℕ} {F : Laws A X S} {k B r : ℕ}
    {l g : Filter ℕ} {a w J : ℕ → ℝ}

def Native (g : Filter ℕ) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (R : ℕ → ℕ) (Y : Fields X q) (F : Laws A X S) (k : ℕ) : Prop :=
  ∃ r P d L : ℕ, 2 ≤ r ∧ 1 ≤ P ∧ ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in g,
    ∀ x : X, ‖x‖ ≤ 1 → ∀ n M t : ℕ, ∀ hn : n ≤ S s,
    L ≤ t → t ≤ R s → t ≤ n → P*(1+n) ≤ M → M ≤ S s →
      Ticket (q s (R s)) (positive (hq s (R s)) hκ) n
        (Advance.panel_read hκ hq F s x (R s) hn)
        (fun i => Field.tableAt hκ hq R Y s i x) k r
        (C*(1+(M:ℝ))^d * exp (-(c*t)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
