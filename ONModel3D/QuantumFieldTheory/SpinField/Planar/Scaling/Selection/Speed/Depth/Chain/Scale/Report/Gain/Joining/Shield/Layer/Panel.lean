module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Experiment

/-! Assemble the local boxes into the disclosure panel. A previous
task based inside the current box belongs to its prefix. Records
of every disjoint box can be kept in full. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics
open Raw.Exchange (Correct Access Within Free beyond)
open March (Zone Spacing Next)
open Shield.Tree (Balls)

namespace Spot

variable (q : T → Spot L s.length) (σ : Sensor L) (b : U → B)

def panel (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (q : T → Spot L s.length) :=
  Issue.panel σ b s (fun i => (q i).home) (fun i => neighborhood (q i).raw) (fun i => (q i).tree)

def station (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (q : T → Spot L s.length) : Station (board σ b) (panel σ b s q) :=
  Issue.station σ b s (fun i => (q i).home) (fun i => neighborhood (q i).raw) (fun i => (q i).tree)

structure Apart {n : ℕ} (q r : Spot L n) : Prop where
  raw : Disjoint (neighborhood q.raw) r.raw
  tree : Disjoint q.tree r.tree

theorem away {i j : T} (h : Apart (q j) (q i)) :
    ((panel σ b s q).all j).Adds (beyond (Λ := L.region) (q i).raw (q i).tree) :=
  total_away ⟨Subset.refl _,fun _ _ he => he⟩ (q j).margin h.raw h.tree

theorem free {E : Type} [MetricSpace E] {G : Balls T E} {Z : Zone G} {D : Frontier.Layout T}
    (h : (q t).Fits σ)
    (ha : ∀ j, D.apart t j → Apart (q j) (q t))
    (hp : ∀ j, Raw.earlier Z D t j → source (q j).home ∈ (q t).tree →
      (q j).home ∈ (q t).past) :
    Free (Λ := L.region) (panel σ b s q) ((q t).known σ b s) Z D t (q t).raw (q t).tree := by
  refine ((q t).subtree σ b h).free (station σ b s q) ?_
    (fun j hj he => (q t).remembers σ b (hp j hj he)) ?_
    (fun j _ hj => away q σ b (ha j hj))
  · intro j i hi
    change i.val ∈ (one σ b s (q j).home).pins at hi
    rw [Issue.one_pins] at hi
    exact hi
  intro j _ hj
  exact disjoint_left.mp (ha j hj).tree ((q j).contains (q j).root)

variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    (w : T → Weight L.region (L.State B U))

def probes (σ : Sensor L) (b : U → B) (s : List (Stage (Word B m × U)))
    (q : T → Spot L s.length) (w : T → Weight L.region (L.State B U)) (i : T) :=
  (q i).probe σ b s (w i)

theorem parcel (h : (q t).Fits σ) : Parcel (station σ b s q) (q t).raw (q t).tree t
    (probes σ b s q w t) where
  inside := (q t).margin
  cover _ hi hj := mem_sdiff.mpr ⟨hi,hj⟩
  rim := angles_add fun _ hi => mem_sdiff.mpr
    ⟨(q t).margin (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  tree := (q t).subtree σ b h
  center := (q t).contains (q t).root
  small := total_within ((q t).support σ b h)
  read := rfl

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
