module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Initial

/-! The actual insertion series takes each invariant low vector into the signed invariant sector. -/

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

open Acceleration.Euclidean (seed seed_homogeneous)
variable (o : Euclidean.Operations S.F r H δ η θ C)

theorem seeded (hz : PairedSource sp S z) (ho : o.Covariant) (hs : Seed.Symmetric o)
    (hq : 1 ≤ q) (t : ℝ) (v : Sheet Site U) (hv : v ∈ inputs sp p) :
    (seed S z p₀ o hq).series.run t v ∈ activities S.F u r (q^2) η :=
  ⟨seed_homogeneous S z p₀ o ho hq t v hv.1,Seed.run S z p₀ o hs hq t v
    (source_on sp S z p₀ hz v hv)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
