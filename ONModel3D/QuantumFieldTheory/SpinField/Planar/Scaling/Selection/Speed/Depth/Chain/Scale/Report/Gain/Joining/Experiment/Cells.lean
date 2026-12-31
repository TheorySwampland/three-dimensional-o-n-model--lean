module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Microscopic

/-! Inside the planar chart each private coordinate reads the exact
ungrouped input. This includes the initial singleton channel. -/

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

namespace Rows

variable (r : Rows L B) (t : Balance.Track B ρ J b G)

variable (p : Prices L B) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)

open Carrier.Balance (Image)
open History (single origin)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

def slots {i N : ℕ} (h : ∀ z ∈ box N, (i,z) ∈ L.nodes) : ↥(box N) ↪ L.Index where
  toFun z := .inr ⟨(i,z.val),h _ z.property⟩
  inj' _ _ he := Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj he)))

theorem initial (h : box N ⊆ L.leaf) : ((r.volume t p hν).frame J).Full N := by
  let a := slots (L := L) (i := 0) (N := N) fun z hz => (L.base z).mpr (h hz)
  refine Growth.Private.Frame.full_of_slots _ a (fun _ => rfl) (fun _ x => x)
    (fun w z => L.atom_eq w ((L.base z.val).mpr (h z.property))) ?_
  intro η w z
  have hz : child 0 z.val (origin 0) = z.val := by simp [child,width,origin]
  apply Image.of_mean
  intro f
  change (J (L.input w z.val)).mean f = (J (L.input w (child 0 z.val (origin 0)))).mean f
  rw [hz]

def cell (h : L.Around i N) (z : ↥(box N)) : Growth.Cell t (r.volume t p hν).experiment i z.val where
  index := .inr ⟨(i+1,z.val),(h _ z.property).1⟩
  level := rfl
  atom x := x
  output w := congrArg b (L.atom_eq w (h _ z.property).1)
  distribution η w := by
    have he : L.word b i w z.val = Growth.source (r.volume t p hν).experiment i z.val w :=
      funext fun d => congrArg (b ∘ L.atom i w) ((h _ z.property).2 d)
    change Image (History.retarget t (r.rule i z.val) (L.word b i w z.val))
      (History.retarget t (r.rule i z.val) (Growth.source (r.volume t p hν).experiment i z.val w)) id
    apply Image.of_mean
    intro f
    change (History.retarget t (r.rule i z.val) (L.word b i w z.val)).mean f = _
    rw [he]

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
