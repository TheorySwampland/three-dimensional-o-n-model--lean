module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkNatural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Kernel

/-! All terms of the actual root insertion transform by the same price ratio. -/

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
    {e : Local.Repricing F G c a₀ o g x y}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}

variable {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}

open Network.Volume (Space)
open Precision.Seed (Bare)
open scoped NNReal

variable {b t : ℝ} {θ : Wide} {E : Set (Flow.Family × Space)}

namespace Stage

variable {M : Rates} (A : Stage e s hK hc v M t)
    (h : Ample G T K) (hs : Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val) (hE : MeasurableSet E)

theorem natural (X : Finset Site) : (A.bare h hs hb hw hE X).Natural := by
  unfold bare
  apply Bare.Natural.add
  · apply Bare.Natural.add
    · apply Bare.Natural.add
      · exact Bare.contact hs A.contact hc hw r X
      exact Transfer.natural _ fun {_ _} _ _ => Drift.balance A.drift hw A.drift_one
    exact Shell.natural A.shell _ _ hw A.shell_one X
  exact Bulk.natural hb hE A.bulk _ _ hw A.bulk_one X

theorem located (X : Finset Site) : (A.bare h hs hb hw hE X).Located := by
  unfold bare
  apply Bare.add_located
  · apply Bare.add_located
    · apply Bare.add_located
      · exact A.contact.located hs hc hw r X
      exact Bare.located_ofRows hw _ _
    exact Bare.located_ofRows hw _ _
  exact Bare.located_ofRows hw _ _

end Stage
end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
