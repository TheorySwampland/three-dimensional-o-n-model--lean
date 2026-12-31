module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Cells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Action

/-! Enlarge the chart along a single filter. Coverage and the coordinate
symmetries are required eventually for each fixed finite test. -/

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

open Growth.Private (Frame First Guarded Records Equivariant)
open Recovery.Letter.Restart.Symmetry (Group3)
variable {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {β : Group3 →* Equiv.Perm B}

structure Family (ι B : Type) [Fintype B] (ν : ProbabilityMeasure (SpinConfiguration 2))
    (m : ℕ) where
  layout : ι → Layout m
  rows : ∀ j, Rows (layout j) B
  prices : ∀ j, Prices (layout j) B
  free : IsFreeBoundaryState betaChi ν

namespace Family

variable (f : Family ι B ν m) (t : Balance.Track B ρ J b G)

def volume (j : ι) := (f.rows j).volume t (f.prices j) f.free

def trial (j : ι) := (f.volume t j).experiment

def record (j : ι) (i : ℕ) (x : (f.trial t j).State) :=
  (f.rows j).record t (f.prices j) f.free i x

def initial (j : ι) : Frame (f.trial t j) (Word B m) U 0 :=
  (f.volume t j).frame J

structure Expands (l : Filter ι) : Prop where
  base : ∀ N, ∀ᶠ j in l, box N ⊆ (f.layout j).leaf
  layers : ∀ i N, ∀ᶠ j in l, (f.layout j).Around i N

def Turns (l : Filter ι) (β : Group3 →* Equiv.Perm B) : Prop :=
  ∀ g S, ∀ᶠ j in l, ∃ a : Turn (f.layout j) B,
    a.Matches g (f.rows j) (f.prices j) ∧ a.Central β g S

variable {f}

theorem Expands.records (h : f.Expands l) : Records l (f.trial t) t (f.record t) := by
  intro i N
  filter_upwards [h.layers i N] with j hj
  refine ⟨(f.rows j).cell t (f.prices j) f.free hj,?_,?_⟩
  · exact (Rows.slots (L := f.layout j) (N := N) (i := i+1)
      fun z hz => (hj z hz).1).injective
  exact fun x z => (f.layout j).atom_eq x (hj _ z.property).1

theorem Turns.equivariant (h : f.Turns l β) : Equivariant β l (f.initial t) := by
  apply Volume.equivariant (a := f.volume t)
  intro g S
  filter_upwards [h g S] with j hj
  obtain ⟨a,ha,hc⟩ := hj
  exact ha.acts t f.free hc

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
