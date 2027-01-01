module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkReading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.ShellReading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.DriftRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Translation

/-! Select all four root terms on a common real arc. The geometric rates precede the choice of center, observation, and support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (s : F.Solvable ι T d o W)

variable (hK : 0 ≤ K) (hc : 1 ≤ c) (v : ℝ → Fin d → ℝ)

open Network.Volume (Space)
open Precision.Seed (Bare)
open scoped NNReal

variable {b t : ℝ} {θ : Wide} {E : Set (Flow.Family × Space)}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)

structure Rates where
  contact : ℝ
  drift : ℝ
  shell : ℝ
  bulk : ℝ

structure Stage (e : Local.Repricing F G c a₀ o g x y) (s : F.Solvable ι T d o W)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (v : ℝ → Fin d → ℝ) (M : Rates) (t : ℝ) where
  contact : Start.Contact.Plan G (Start.Contact.drive s.motor e v) M.contact t
  drift_one : 1 ≤ M.drift
  shell_one : 1 ≤ M.shell
  bulk_one : 1 ≤ M.bulk
  R : ℝ≥0
  S : ℝ≥0
  U : ℝ≥0
  drift_small : ‖t‖ < (R:ℝ)
  shell_small : ‖t‖ < (S:ℝ)
  bulk_small : ‖t‖ < (U:ℝ)
  drift : VectorSeries.Series (RealArc.drift s.motor a₀ x v) M.drift R t
  shell : Shell.Expansion (shellKernel e s hK hc v) M.shell S t
  bulk : Bulk.Expansion (localKernel e s hc v K) M.bulk U t

include h hs hb in
theorem stage (hv : AnalyticAt ℝ v 0) :
    ∃ M : Rates, ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (Stage e s hK hc v M t) := by
  obtain ⟨C,_,hC⟩ := Start.Contact.drive_plan s.motor e v hv
  obtain ⟨D,hD,R,_,hR⟩ := VectorSeries.center _ (drift_analytic e s.motor hv)
  obtain ⟨L,hL,S,_,hS⟩ := shell_series e s hK hc v h hs hv
  obtain ⟨B,hB,U,_,hU⟩ := bulk_series e s hc v h hs hb hv
  refine ⟨⟨C,D,L,B⟩,?_⟩
  filter_upwards [hC,hR,hS,hU] with t ht hr hs hu
  exact ⟨⟨ht.some,hD,hL,hB,R,S,U,hr.1,hs.1,hu.1,hr.2.some,hs.2.some,hu.2.some⟩⟩

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
