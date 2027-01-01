module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Complete

/-! One registered kernel now contains the volume, magnetic contacts, drift and all three marked terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer (Values)
open Transfer.RealArc (Stage Rates)
open Precision.Seed (Bare)
open Network.Volume (Space)

variable {G : Frame κ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Local.Repricing F G c a₀ o g x y}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {Z : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {H b t M : ℝ}
    {θ : Wide} {C : Rates} {E : Set (Flow.Family × Space)}

namespace Full

variable (A : Full e Z hK hc v u r C M t) (h : Ample G T K)
    (hs : Start.Contact.Setup G T u) (hb : Transfer.Bulk.Size G u r b)
    (hw : a₀.val < θ.val) (hE : MeasurableSet E)

def bare (X : Finset Site) : Bare G u r X a₀ θ (Stage.rate G T b r d C + M) :=
  (A.stage.bare h hs hb hw hE X).add (Seam.bare A.expansion A.positive A.law hw A.one X)

def rooted (H : ℝ) : Bare.Rooted G u r H a₀ θ (Stage.rate G T b r d C + M) :=
  (A.stage.rooted h hs hb hw hE H).add (Seam.rooted A.expansion A.positive A.law hw A.one H)

theorem centered (hX : Precision.Count.Connected H X) (h₀ : Register.anchor X = 0) :
    (A.rooted h hs hb hw hE H).kernel X hX h₀ = A.bare h hs hb hw hE X := rfl

theorem natural (X : Finset Site) : (A.bare h hs hb hw hE X).Natural :=
  Bare.Natural.add _ (A.stage.natural h hs hb hw hE X)
    (Seam.natural A.expansion A.positive A.law hw A.one X)

theorem located (X : Finset Site) : (A.bare h hs hb hw hE X).Located :=
  Bare.add_located _ _ (A.stage.located h hs hb hw hE X)
    (Seam.located A.expansion A.positive A.law hw A.one X)

end Full

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
