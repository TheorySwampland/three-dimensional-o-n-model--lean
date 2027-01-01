module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Replica

/-! The replica has the original sensor at every level of a ready chart.
The unmodified rows give the same statement up to the price cut. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {K : ι → ℕ → Site → Word A m → Law A}

open Recovery.Layer.Band.Tree (child child_mem index_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_tile)
variable {C H₀ j : ℕ} {a : Sample A m} {c : Profile ν r κ η a.depth}

open Joining.Shield.Frontier.Letter.Physical (restore)
open Stress.Fixed.Construction.Mesh.Root.Block (tile)
namespace Profile.Ready

variable (h : Ready a c i (reach m i C)) (D : ℕ → Site → Word A m → Law A)
    (hr : ∀ j z, (a.layout.grow (a.depth+1)).Regular j z)

include h in
theorem node (hj : j ≤ a.depth+1+i) (z : Site)
    (hz : z ∈ box (reach m (a.depth+1+i-j) C)) :
    (j,z) ∈ (a.layout.grow (a.depth+1)).nodes := by
  refine h.expanded.contains_level hj ?_
  rw [← reach_add,Nat.add_comm (a.depth+1+i-j),reach_add]
  exact Critical.Cut.box_subset (reach_enlarges _ _ _) hz

include h in
theorem bottom (z : ↥(a.layout.grow (a.depth+1)).leaf)
    (hz : z.val ∈ box (reach m (a.depth+1+i) C)) (d : ↥(box m)) :
    a.readers.pins (z,d) = tile 0 c.scale (child m z.val d) ∧
      ∀ σ, (a.restart r.kernel D).rows.sensor z d (read _ σ) = c.sensor.read σ (child m z.val d) := by
  rw [reach_add] at hz
  exact ⟨(h.localBox.cell _ hz z.property d).1,h.localBox.reading D z hz d⟩

include h in
theorem leaf (z : Site) (hz : z ∈ box (reach m (a.depth+1+i) C)) :
    Placed (a.restart r.kernel D).rows r.kernel c.sensor 0 z := by
  rw [reach_add] at hz
  exact .leaf (h.localBox.room hz) (h.localBox.reading D ⟨z,h.localBox.room hz⟩ hz)

include h hr in
theorem placed (hj : j ≤ a.depth+1+i) (z : Site)
    (hz : z ∈ box (reach m (a.depth+1+i-j) C)) :
    Placed (restore (a.restart r.kernel D).rows ∅ r.kernel) r.kernel c.sensor j z := by
  refine Placed.nested _ ?_ hr hj ?_ z hz
  · intro w hw
    rw [reach_add] at hw
    exact .leaf (h.localBox.room hw) (h.localBox.reading D ⟨w,h.localBox.room hw⟩ hw)
  intro j hj v
  simp [restore]

include h hr in
theorem actual (hj : j ≤ a.depth) (z : Site)
    (hz : z ∈ box (reach m (a.depth+1+i-j) C)) :
    Placed (a.restart r.kernel D).rows r.kernel c.sensor j z := by
  refine Placed.nested _ (h.leaf D) hr (by omega) ?_ z hz
  exact fun t ht w => congrFun (a.original r.kernel D (show t ≤ a.depth by omega)) w

end Profile.Ready

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
