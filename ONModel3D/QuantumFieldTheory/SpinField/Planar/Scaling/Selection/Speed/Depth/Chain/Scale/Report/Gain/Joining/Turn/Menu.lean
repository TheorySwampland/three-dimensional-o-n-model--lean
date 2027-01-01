module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Transition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Sheet

/-! Pass the signed source through the prescribed price reduction. This gives the actual low menu of the reserved linear system. -/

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
open Eliminate (low)
open scoped Topology
variable {Q : FieldLaw 2} {Δ p p' d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (sp : Spectrum Q Δ)
    (S : Calibration.High.Supply κ Q Δ p d u η)

open Grade.Fixed (includeBand)
open Letter.Packet.Field.Annulus.Symmetry (sector fixed)
open Acceleration.Bundle (Sheet flat)
open Acceleration.Menu (Signal)
variable {θ : Wide} {a m : ℕ} {H δ C σ T q : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A S.F u Δ σ} {h : Slot.Room S.F u θ (S.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Acceleration.Menu.Column S s h hw r m j i b k C T)
    (p₀ : Cluster.Scheme S.F u r H δ m a)
local notation "U" => low Q Δ p
local notation "E" => Mass S.F u
local notation "Z" => sector sp.system sp.orthogonal p

theorem source_menu (hz : PairedSource sp S z) (v : Z) :
    Fixed η (z.Y.J (includeBand sp v)) := by
  rw [z.price]
  intro g
  have hi := Seed.paired_drop hw (hz v g)
  have he := hi.includeCell (z.size.allow S.h) (Finset.Subset.refl {0}) (Finset.Subset.refl {0})
  exact he.slot

theorem menu_input (hz : PairedSource sp S z)
    (v : Sheet Site U) (hv : v ∈ inputs sp p) :
    Bundle.repeatAlong id z.Y.J v ∈ singles S.F u η := by
  refine ⟨Bundle.flat_repeat _ _ _ hv.1,fun i => ?_⟩
  exact source_menu sp S z hz ⟨(v i).val,(v i).property,hv.2 i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
