module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Neighboring annuli have disjoint support even at the level of
the underlying spins. The previous report is a hidden bundle for
the next passage on the same finite law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference TreeJet Finset NonGaussian
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open TreeJet.Layout (budget)
open scoped Classical

variable {A : Type} [Fintype A] {m N j d e B L k : ℕ} {p : Site}
    {K : Channel (width m) A} {Q : Model (↥(domain m j) → A)} {r δ η : ℝ}
    (h : Placed m N j d p) (g : Placed m N j e p) (hc : Meet.Mixing.Interior K)

include h g in
theorem Placed.hidden (he : 4*d ≤ e) :
    TreeJet.Layout.outer m (j^N) d p ⊆ TreeJet.Layout.inner m (j^N) e p := by
  have hh : (4:ℝ)*d ≤ e := by exact_mod_cast he
  exact fun _ hx => g.room.within ((h.room.limit hx).trans (by linarith only [hh]))

def Placed.previous (he : 4*d ≤ e) :
    Entry.Bundle K j (j*Entry.cost N j) ↑(TreeJet.Layout.inner m (j^N) e p) (h.sample hc) :=
  (h.sensor hc).bundle.mono (coe_subset.mpr (h.hidden g he)) (Nat.le_mul_of_pos_left _ h.positive)

variable [Nonempty A]

theorem Placed.transition (he : 4*d ≤ e) (hB : budget m N ≤ B)
    (hq : Transferable K B j k r δ η Q) :
    Passage Q k r δ η ↑(TreeJet.Layout.outer m (j^N) e p) (g.sample hc) (h.sample hc) :=
  g.passage hc hB hq (h.previous g hc he)

omit [Nonempty A] in
theorem Placed.remote (P : Sensor A 0 L) {n : ℕ} (hn : 32*(n:ℝ) ≤ width L * (d+1:ℝ))
    (o : Entry.Output A (TreeJet.Layout.report m (j^N) d p)) :
    DependsOn ((h.sample hc).recentered P (center 0 L p) o) (box (n-1) : Set Site)ᶜ := by
  have hu : (h.sample hc).Uses ↑(TreeJet.Layout.inputs K (j^N) d p) :=
    Entry.sample_uses (h.sensor hc).within
  have hd := hu.obs P (U := ↑(Block.region 0 L (TreeJet.Layout.inputs K (j^N) d p)))
    (fun _ hi => Block.tile_subset hi) o
  intro σ τ hστ
  apply hd
  intro x hx
  apply hστ
  change -(center 0 L p) + x ∉ box (n-1)
  rw [← sub_eq_neg_add]
  intro hx'
  have hi := TreeJet.Layout.raw_core h.room (show dist (center 0 L p) (center 0 L p) ≤
    4*(width L:ℝ) by rw [dist_self]; positivity) hn
    (Critical.Cut.box_subset (Nat.sub_le _ _) hx')
  exact (TreeJet.Layout.inputs_sides hc (Block.mem_region.mp hx)).2 (Block.mem_region.mp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
