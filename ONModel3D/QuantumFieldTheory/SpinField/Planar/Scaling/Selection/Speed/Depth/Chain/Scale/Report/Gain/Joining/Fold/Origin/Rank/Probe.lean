module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Rank.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.CubicRead

/-! The printed exterior probe provides the simple real pole before adjoining any magnetic coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank

open Critical Network
open Letter.Period.Magnetic
open Letter.Period
open Flow.Mark (panel)
open Flow.Joint.Change (kernelMatrix weightedPanel)
open scoped Matrix

variable {Q : FieldLaw 2} {Δ : ℝ}

open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Letter.Period
open Chain.Scale.Cap.Physical (Template)
open Flow.Joint.Change (realArray)
open Flow.Slot (table)
open Flow.Mark (Book Trace)

variable {R : Spacing} {q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {j b r : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {w : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

    (f : Template σ e w y R q b j (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d))
    {η : Flow.Wide} (h : Flow.Slot.Room f.frame (1/3) η (f.frame.ratio.val^3))
    (p : Flow.Slot.Placement f.frame (1/3))
    {x : (Fin r → ℝ) → Table.Map f.frame.Tone} (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = f.frame.slice (table f.result) η.width)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ) (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    {L : Short.Cubic.Functional (Separated.Quotient Z M)}
    {B : Short.Cubic.DualMap κ (Separated.Quotient Z M)}
    (hi : ∀ x, Flow.Mark.gram (J := Separated.Quotient Z M) f.frame L (B x) = x)

local notation "Q₀" => Separated.Quotient Z M
local notation "C₀" => panel (J := Q₀) f.frame L B hi
local notation "C₁" => weightedPanel (R := Q₀) C₀ (f.frame.ratio.val^3)
local notation "S₀" => realArray Z M (Flow.Invariant.spread σ e w)
local notation "P₀" => realArray Z M (Flow.Invariant.fold σ e w)
local notation "σ₀" => Separated.residue (M := M) hz

include h p hx h₀

set_option maxHeartbeats 1500000 in
theorem probe {z : Q₀}
    (hL : Flow.Mark.Dilates (Flow.Mark.moment (J := Q₀) L) f.frame.ratio z)
    (hw : f.book.Printed (J := Q₀) L B f.frame ((Trace.jet Z M).diagram (table f.result) η x)) :
    Pole.Simple (fun k => Pole.realMatrix (J := Q₀) σ₀
      (kernelMatrix (R := Q₀) C₁ P₀ S₀ k))
      (Pole.realMatrix (J := Q₀) σ₀ (realArray Z M f.result.data.project)) 1 := by
  have htest := Book.probe (u := 1/3) (η := η) (γ := f.frame.ratio.val^3) (J := Q₀)
    (L := L) (F := f.frame) (D := B) (b := f.book)
    (R := (Trace.jet Z M).diagram (table f.result) η x) (r := z)
  have hb := htest f.book_ends hi hL h p hw (k := 1) one_pos 0
  exact f.simple (L := L) (B := B) (hd := hi) h p hx h₀ Z M hz hb (one_ne_zero : (1:ℕ) ≠ 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Rank
end
