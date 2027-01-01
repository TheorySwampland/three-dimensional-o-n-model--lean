module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Spatial

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Mounted

/-! The exact operator in the reserved block sends constant signed graphs to constant signed graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Critical Filter
open Calibration.High (table)
open Calibration.High.Interpret (Stamp)
open Joint.Change (exterior)
open Eliminate (low)
open Slot (atLevel ladder_entries)
open Experiment.Price (rotate)
open scoped Topology
variable {Q : FieldLaw 2} {Δ p p' d σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p'))
    (S : Calibration.High.Supply κ Q Δ p d u η)
    (b : Mark.Book κ) (he : S.F.ends = b.ends)
    (hf : Mark.Group.Band.Covariant sp e (Mark.column S.F ℝ))
    (hr : Mark.Group.Band.Covariant sp e (b.rear ℝ Frame.unit))
local notation "Z" => Table.Map S.F.Tone

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Mobius.Table (Outside)
open Eliminate (Label)
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ p')] {a₀ b₀ C z : ℝ} {r₀ β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal p')}
    {y : OrthonormalBasis (Fin r₀) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a₀ b₀ →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a₀ b₀ C β n c₀ d₀ z)
    (hs : S.F.ends = t.book.ends)
include hs

open Acceleration.Bundle (Sheet)
open Lag (Collar)
omit hs in
theorem projected {δ r : ℝ} {m a : ℕ} (w : Collar S.F u r δ a) (n : ℕ)
    (x : Sheet Site (Mass S.F u)) (hx : x ∈ Bundle.flat Site (Mass S.F u)) (i : Site) :
    Bundle.forward w S.m m n x i = w.step S.m m n (x i) := by
  rw [Bundle.forward,Bundle.Blocks.advance_apply,w.step_apply]
  exact Finset.sum_congr rfl fun j _ => congrArg (Bundle.single w S.m n j) (hx _ i)

theorem forward {δ r : ℝ} {m a : ℕ} (w : Collar S.F u r δ a) (n : ℕ)
    (x : Sheet Site (Mass S.F u)) (hx : x ∈ singles S.F u η) :
    Bundle.forward w S.m m n x ∈ singles S.F u η := by
  refine ⟨Bundle.Blocks.flat_advance _ _ _ hx.1,fun i => ?_⟩
  rw [projected S w n _ hx.1,w.step_apply]
  apply grid_sum
  exact fun g => transforms_lift sp e S t hs n g _ _ (hx.2 i g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
