module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Sphere.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Coefficient

/-! The measured column, inverse pairing, occupied cap and linearized link are all read at the same point of the stationary arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier Fiber)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {R : Rigid} {γ : Group3} {p p' : Root} {w z : Flow.Family}
    {i j : Pair G} {W V P : Values}
set_option maxHeartbeats 950000
open QFTInfra.Foundation (Point)
open Transfer.RealArc (column sampled shrink shell)
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c t : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u)
local notation "W₀" => Contact.raw F o η x t
local notation "C₀" => Transfer.RealArc.column e s v t
local notation "D₀" => Transfer.RealArc.matrix e s t
local notation "L₀" => sampled (shrink s) η x t
local notation "Y₀" => sampled (shell s) η x t
set_option maxHeartbeats 1400000
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Calibration.Parent.Seed.Kernel (PairInvariant)
open Filter
open scoped Topology

structure Evidence (τ : ℝ) : Prop where
  fit : Fit F
  aligned : Intrinsic.Aligned F G
  cost : 1 ≤ c
  shifts : Place.Invariant F (Contact.raw F o η x τ)
  turns : Cube.Preserves F (Contact.raw F o η x τ)
  columnLaw : Turn.Column.uniform G (Transfer.RealArc.column e s v τ)
  pairs : PairInvariant G (Transfer.RealArc.matrix e s τ)
  near : Near s.motor (Contact.raw F o η x τ)
  sides : Turn.Integral.Seam.Sides s.motor (Contact.raw F o η x τ)
  link : PairInvariant G (fun i => Seam.Actual.link e s v i τ)
  drive : ∀ (i : Contact.Key G d) n j, Contact.drive s.motor e v i τ (n,j,i.2) =
    v τ i.2 * (Contact.coefficient s.motor (Contact.move e.ends i.1)).form
      (Contact.raw F o η x τ) (n,j,i.2)

theorem evidence (hc : 1 ≤ c) (hS : Intrinsic.Sample e T 0 (𝓝[≠] 0))
    (h₉ : ∀ᶠ τ in 𝓝[≠] (0:ℝ),
      let Q := Contact.raw F o η x τ
      Place.Invariant F Q ∧ Cube.Preserves F Q ∧
      Turn.Column.uniform G (Transfer.RealArc.column e s v τ) ∧
      PairInvariant G (Transfer.RealArc.matrix e s τ) ∧
      Near s.motor Q ∧ Far s.motor Q ∧
      Turn.Integral.Sphere.Respects T s.density Q ∧
      Turn.Integral.Seam.Sides s.motor Q ∧
      ∀ j, PairInvariant F (fun p => s.motor.linkRow.form Q (p,j))) :
    ∀ᶠ τ in 𝓝[≠] (0:ℝ), Evidence e s v τ := by
  filter_upwards [h₉,(Seam.Actual.link_value e s v).filter_mono nhdsWithin_le_nhds,
    (Contact.drive_form s.motor e v).filter_mono nhdsWithin_le_nhds] with τ ht hl hd
  obtain ⟨hi,ht,hC,hD,hN,_,_,hA,hM⟩ := ht
  refine ⟨hS.fit,hS.aligned,hc,hi,ht,hC,hD,hN,hA,?_,hd⟩
  simp only [hl]
  exact cast_pair e.ends (pair_sum (M := fun j p =>
    s.motor.linkRow.form (Contact.raw F o η x τ) (p,j)) hM (v τ))

variable {e s v}

theorem Evidence.raw (A : Evidence e s v t) :
    Covariant R G u r X Y W₀ W₀ :=
  raw_turn A.aligned A.shifts A.turns

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
