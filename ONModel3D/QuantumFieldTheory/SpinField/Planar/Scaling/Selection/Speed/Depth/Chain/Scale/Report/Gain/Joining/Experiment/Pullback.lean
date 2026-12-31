module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Marginal

/-! The restart depth can be chosen separately for each finite screening
test. Every projection still has the original weighted law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

variable {R : Layout m} {k : ℕ} {r : Rows L B} {v : Rows R B}
    {t : Balance.Track B ρ J b G} {h : Extends L R k}


open LayerBridge.Exterior (read)

def pullback {X Y : Type} (Q : Ports Y) (u : X → Y) : Ports X where
  all i x y := Q.all i (u x) (u y)
  visible i x y := Q.visible i (u x) (u y)
  kept i x y := Q.kept i (u x) (u y)

structure Restart (r : Rows L B) (H : Word B m → Law B) where
  depth : ℕ
  layout : Layout m
  rows : Rows layout B
  embedding : Extends L layout depth
  separate : layout.Separate
  copies : Copies embedding r rows H
  agrees : ∀ σ, Extends.Agrees L depth H r rows (read L.region σ) (read layout.region σ)

namespace Restart

variable (a : Restart r ρ.kernel) (t : Balance.Track B ρ J b G)
    (p : Prices L B) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

def volume := a.rows.restart t p.atLayer a.depth hν

def lift (Q : Ports (r.volume t p hν).State) : Ports (a.volume t p hν).State :=
  pullback Q (a.embedding.project b)

theorem deep {Q : Ports (r.volume t p hν).State} {z : Site} {w n : ℕ} {E : ℝ}
    (hd : Deep (a.volume t p hν).experiment.mass (a.lift t p hν Q) z w n E) :
    Deep (r.volume t p hν).experiment.mass Q z w n E :=
  a.embedding.deep t p hν a.separate a.copies a.agrees hd
    ⟨fun _ _ _ => id,fun _ _ _ => id,fun _ _ _ => id⟩

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
