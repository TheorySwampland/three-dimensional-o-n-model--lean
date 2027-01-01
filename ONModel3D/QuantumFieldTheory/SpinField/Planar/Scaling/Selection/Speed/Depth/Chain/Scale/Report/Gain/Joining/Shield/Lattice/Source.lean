module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Defined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rebuilt

/-! All physical sensor readings needed in the march come from the
same accepted chart. Restoring the original rows extends that chart
up through the observation level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Critical (mem_box_norm)
open Recovery.Layer.Band.Tree (combine index_iff child child_mem offset)
variable {C h : ℕ}

open Layer.Sensor (pins)

open MeasureTheory NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (Sample Profile Placed Rows PricesAt)
open Frontier.Letter.Physical (restore)

variable {B : Type} [Fintype B] [Nonempty B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {ρ : Tier.Route B (Word B m)} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ δ : ℝ} {j k : ℕ} {rows : Rows L B} {y₀ : Profile ν ρ κ δ k}

structure Source (rows : Rows L B) (y₀ : Profile ν ρ κ δ k)
    (h v R : ℕ) (o : Space) (σ : Sensor L) : Prop where
  scene : Scene L y₀.scale (h+1) v R o σ
  reads : Sensor.Reads σ rows
  height : h ≤ y₀.height
  depth : k ≤ h
  nodes : ∀ j ≤ h, ∀ z ∈ box (depthBox m (h+1) (cube o v R) (j+1)), (j,z) ∈ L.nodes
  original : ∀ j ≤ k, ∀ z ∈ box (depthBox m (h+1) (cube o v R) (j+1)),
    Placed rows ρ.kernel y₀.sensor j z
  restored : ∀ j ≤ h, ∀ z ∈ box (depthBox m (h+1) (cube o v R) (j+1)),
    Placed (restore rows ∅ ρ.kernel) ρ.kernel y₀.sensor j z
  bottom : ∀ z : ↥L.leaf, z.val ∈ box (Experiment.reach m h (cube o v R)) →
    ∀ d η, rows.sensor z d (LayerBridge.Exterior.read L.region η) = y₀.sensor.read η (child m z.val d)

namespace Source

theorem ready {w : Sample B m} {p : Profile ν ρ κ δ w.depth} (hm : 0 < m) (hR : 100 ≤ R)
    (hr : Regular (w.layout.grow (w.depth+1)))
    (hf : Profile.Ready w p j (Experiment.reach m j (cube o v R)))
    (K : ℕ → Site → Word B m → Law B) :
    Source (L := w.layout.grow (w.depth+1)) (w.restart ρ.kernel K).rows p
      (w.depth+1+j) v R o w.readers.pins where
  scene := by
    refine inhabited_scene hm hR hr (w.layout.grow_separate w.separate _)
      ?_ ?_ (fun z hz d => (hf.bottom K z hz d).1) w.readers.disjoint
    · intro z hz
      exact hf.node le_rfl z (by rw [Nat.sub_self]; exact hz)
    rw [Experiment.reach_add]
    exact hf.localBox.region
  reads := w.reads _ _
  height := hf.height
  depth := by omega
  nodes i hi z hz := hf.node hi z (by
    rw [depthBox,Nat.succ_sub_succ_eq_sub] at hz
    exact hz)
  original i hi z hz := hf.actual K hr hi z (by
    rw [depthBox,Nat.succ_sub_succ_eq_sub] at hz
    exact hz)
  restored i hi z hz := hf.placed K hr hi z (by
    rw [depthBox,Nat.succ_sub_succ_eq_sub] at hz
    exact hz)
  bottom z hz d := (hf.bottom K z hz d).2

variable (f : Source rows y₀ h v R o σ)

include f in
theorem leaf : box (Experiment.reach m h (cube o v R)) ⊆ L.leaf := by
  intro z hz
  exact (L.base z).mp (f.nodes 0 (Nat.zero_le _) z (by
    rw [depthBox,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    exact hz))

include f in
theorem sensor (η : SpinConfiguration 2)
    (i : ↥(box (Experiment.reach m (h+1) (cube o v R)))) :
    rows.sensor (pixelSite f.leaf i).1 (pixelSite f.leaf i).2
      (LayerBridge.Exterior.read L.region η) = y₀.sensor.read η i.val := by
  have hi : (pixelSite f.leaf i).1.val ∈ box (Experiment.reach m h (cube o v R)) := by
    apply index_iff.mpr
    rw [← Layout.reach_succ]
    exact i.property
  rw [f.bottom _ hi]
  exact congrArg (y₀.sensor.read η) (pixelSite_slot f.leaf i)

end Source

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
