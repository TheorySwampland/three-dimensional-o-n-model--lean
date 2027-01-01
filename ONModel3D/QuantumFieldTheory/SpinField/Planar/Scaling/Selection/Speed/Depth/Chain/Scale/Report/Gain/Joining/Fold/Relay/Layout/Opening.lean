module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Opening

/-! The hidden record may be any bundle in the inner region. This
covers both a previous full ring and the individual template words.
The outer experiment keeps arbitrary private randomness. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Placed

open Critical Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet.Layout (inner outer budget depth reach)
open TreeJet.Entry (Bundle cost cost_le paired)
open scoped Classical

variable {A I J : Type} [Fintype A] [Nonempty A] [Fintype I] [Fintype J]
    {m N j d B k : ℕ} {p : Site} {K : Channel (width m) A}
    (h : Placed m N j d p) (hc : Meet.Mixing.Interior K) (hB : budget m N ≤ B)
    {P : Kernel (↥(domain m j) → A) I} {V : Kernel (↥(domain m j) → A) J}
    (v : Bundle K j (j * TreeJet.Entry.cost N j) ↑(TreeJet.Layout.inner m (j^N) d p) P)
    (hv : Entry.Exterior m N j d p V)

set_option maxHeartbeats 1000000

include h hc hB v hv

theorem opening :
    Opening K B j (TreeJet.Layout.depth m (j^N) d) (TreeJet.Layout.reach m (j^N) d) (TreeJet.Layout.origin m (j^N) d p)
      (h.sensor hc).within P V := by
  have hb : j ≤ B*j := Nat.le_mul_of_pos_left _ (by unfold budget at hB; omega)
  obtain ⟨hr,hu⟩ := h.parameters hB
  have g := h.annular hc
  have hsep : Disjoint (↑(TreeJet.Layout.outer m (j^N) d p) \ ↑(TreeJet.Layout.inner m (j^N) d p) : Set Site)
      ↑(TreeJet.Layout.inner m (j^N) d p) := Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
  refine ⟨domain_bound hB,h.degree.1,h.length.trans hb,hr,hu,⟨P.privateLaw,V.privateLaw,?_,?_⟩,
    ⟨j,hb,?_⟩,⟨j,hb,?_⟩⟩
  · intro y z hy
    apply v.reads
    exact fun i hi => hy i (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hi))
  · intro y z hy
    exact hv y z fun i hi => hy i fun he => hi ((Block.mem_move_box _ _ _).mpr (mem_box_norm.mp he))
  · exact g.bundle.sensed.widen (cost_le hB h.large)
  exact (g.bundle.join v hsep).sensed.widen
    ((Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h.positive) _).trans (paired hB h.large))

theorem accurate {r δ η : ℝ} {Q : Model (↥(domain m j) → A)}
    (hq : Transferable K B j k r δ η Q) :
    Q.Accurate (h.sample hc) P V k r δ η :=
  hq (h.opening hc hB v hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Placed
