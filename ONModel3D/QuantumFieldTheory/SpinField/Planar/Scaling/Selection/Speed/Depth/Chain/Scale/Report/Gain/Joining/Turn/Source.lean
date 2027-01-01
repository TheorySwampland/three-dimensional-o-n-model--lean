module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cropped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Lifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Source

/-! One and the same fixed price section supplies every pair of source columns required by the signed insertion. -/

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

def PairedSource : Prop :=
  ∀ (v : Z) (g : Group3), Paired θ g (z.source (includeBand sp v)) (z.source (includeBand sp v))

theorem paired_source (hz : Experiment.Price.Lifted sp S s h hw z)
    (hc : Experiment.Price.ClearAt S.F r) (hv : Spins θ (s.vector j i b k)) :
    PairedSource sp S z := by
  intro v g
  obtain ⟨y,hy,he⟩ := hz v
  rw [he]
  exact clipped h z.size z.fits _ y (graph_fixed hv z.fits hc y hy) g

theorem source_on (hz : PairedSource sp S z)
    (v : Sheet Site U) (hv : v ∈ inputs sp p)
    (g : Group3) (i j : Site) : Paired θ g
      ((Euclidean.source S z p₀).column i v) ((Euclidean.source S z p₀).column j v) := by
  change Paired θ g (z.source (v i)) (z.source (v j))
  rw [hv.1 j i]
  exact hz ⟨(v i).val,(v i).property,hv.2 i⟩ g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
