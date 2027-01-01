module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Reserved
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealQuery

/-! Recover both invariant subspaces on the linear data chosen before any insertion parameter. In particular the chosen inverse preserves the smaller subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw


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
    [FiniteDimensional ℝ (low Q Δ p')] {a₀ b₀ C z₀ : ℝ} {r₀ β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal p')}
    {y : OrthonormalBasis (Fin r₀) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a₀ b₀ →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a₀ b₀ C β n c₀ d₀ z₀)
    (hs : S.F.ends = t.book.ends)



open Grade.Fixed (includeBand)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed)
open Acceleration.Bundle (Sheet flat)
open Acceleration.Menu (Signal)
variable {θ : Wide} {a m : ℕ} {H δ C₀ T q : ℝ} {j i e₀ k : ℕ} {A : Type} [Fintype A]
    {s : Signal A S.F u Δ σ} {h : Slot.Room S.F u θ (S.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Acceleration.Menu.Column S s h hw r m j i e₀ k C₀ T)
    (p₀ : Acceleration.Cluster.Scheme S.F u r H δ m a)
local notation "U" => low Q Δ p
local notation "E" => Mass S.F u
local notation "V" => sector sp.system sp.orthogonal p

open Acceleration.Bundle (flat_repeat repeatAlong)
include hs

theorem input_query (hd : 3 ≤ d) (x : Sheet Site E) (hx : x ∈ singles S.F u η) :
    Bundle.repeatAlong id S.m.Q x ∈ inputs sp p := by
  refine ⟨flat_repeat _ _ _ hx.1,fun i => ?_⟩
  exact Experiment.Price.real_query sp e S t hs hd (x := x i)
    (fun g => (hx.2 i g).observed S.h (Experiment.Price.real_invariant sp e S t hs hd))

omit hs in
theorem input_column (he : Experiment.Price.Embedded sp S)
    (x : Sheet Site U) (hx : x ∈ inputs sp p) :
    Bundle.repeatAlong id S.m.S x ∈ singles S.F u η := by
  refine ⟨flat_repeat _ _ _ hx.1,fun i => ?_⟩
  exact fixed_column S.c (he ⟨(x i).val,(x i).property,hx.2 i⟩)

theorem prepare (hd : 3 ≤ d) (he : Experiment.Price.Embedded sp S)
    (hz : PairedSource sp S z) {w : Lag.Collar S.F u r (r*δ/10) a} {l : ℕ} {P D : ℝ}
    (hr : Reserved S w m l C₀ P D) : Prepared S z w l P D := by
  obtain ⟨d₀,hb,hj,ha,hm,hq,hi⟩ := hr z.Y.J z.Y.right (z.cost S _ _)
  refine ⟨d₀,hb,hj,ha,hm,fun _ => sustain sp hm ?_ ?_ ?_ ?_⟩
  · intro j v hv
    rw [hq]
    exact input_query sp e S t hs hd v hv
  · intro j v hv
    rw [hi]
    exact input_column sp S he v hv
  · intro j v hv
    rw [ha,hi]
    exact Turn.forward sp e S t hs w l _ (input_column sp S he v hv)
  intro v hv
  rw [hj]
  exact menu_input sp S z hz v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
