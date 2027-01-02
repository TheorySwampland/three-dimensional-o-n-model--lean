module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Mounted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw.Physical

/-! Specialize the stamped arc to the same marked book and its exchangeable conformal kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw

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


theorem mounted :
    ∀ᶠ v in 𝓝 S.base, ∀ w : Stamp S.h S.m.a S.o v, w.b = t.book →
      ∀ {K : Critical.Interaction.Kernel 2} {δ : ℝ}, w.L = Grade.law K δ →
        Spherical.Moment.Exchangeable K → Critical.Interaction.Conformal K δ →
        Spherical.Moment.Signed K → Acts sp e S v := by
  have hp := physical sp e S t.book hs (Experiment.Price.front sp e S t hs)
    (Mark.Group.Band.covariant_rear sp e ℝ (d := d₀) rfl)
  filter_upwards [hp] with v hv w hb K δ hL hx hc hK
  refine hv w ?_ (Cube.Raw.preserves w ?_ ?_ hL hx hc hK)
  · rw [hL]
    exact Grade.Raw.law_similar hx hc
  · rw [hb]
    exact Cube.coherent t
  · rw [hb]
    exact t.invariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw
end
