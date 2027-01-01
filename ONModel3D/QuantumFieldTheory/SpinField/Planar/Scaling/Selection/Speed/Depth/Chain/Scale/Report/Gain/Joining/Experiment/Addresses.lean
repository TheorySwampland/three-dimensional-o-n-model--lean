module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pixels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Address

/-! The ancestor map is independent of the enclosing raw spin region. Every
pixel under a fixed child has the same terminal site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

open Translation.Placement (ancestor ancestor_child)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Recovery.Layer.Band.Tree (offset)

namespace Reading

theorem ancestor_add (m i j : ℕ) (z : Site) :
    ancestor m (i+j) z = ancestor m j (ancestor m i z) := by
  induction i generalizing z with
  | zero => simp [ancestor]
  | succ i ih => rw [Nat.succ_add,ancestor,ih,ancestor]

theorem grown (L : Layout m) (i : ℕ) (z : Site) :
    z ∈ (L.grow i).leaf ↔ ancestor m i z ∈ L.leaf := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    change z ∈ (L.grow i).leaves ↔ ancestor m i (index 0 m z) ∈ L.leaf
    rw [← ih,Layout.leaves,mem_biUnion]
    exact ⟨fun ⟨w,hw,h⟩ => (mem_tile.mp h).symm ▸ hw,fun h => ⟨_,h,mem_tile.mpr rfl⟩⟩

theorem root_of_member {Z : Finset Site} (hz : z ∈ Pixels.rawSites m Z k) :
    ancestor m (k+1) z ∈ Z := (grown _ _ z).mp hz

omit [Nonempty A] in
theorem propagate {f g : Site → Law A} (H : Word A m → Law A)
    (he : ∀ y, ancestor m k y = z → f y = g y) :
    ((push (fun _ => H))^[k] f) z = ((push (fun _ => H))^[k] g) z := by
  induction k generalizing z with
  | zero => exact he _ rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',push,push]
    refine congrArg (fun P => (Law.array P).bind H) (funext fun d => ih ?_)
    intro i hi
    refine he i ?_
    rw [ancestor_add,hi,ancestor_child,ancestor]

theorem ancestor_at {h : ℕ} (hk : h+1 ≤ k) {i : Site} {d : ↥(box m)}
    (he : ancestor m (k-h) i = child m z d) :
    ancestor m (k+2) i = ancestor m (h+1) z := by
  rw [show k+2 = k-h+(h+2) by omega,ancestor_add,he,ancestor_child]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
