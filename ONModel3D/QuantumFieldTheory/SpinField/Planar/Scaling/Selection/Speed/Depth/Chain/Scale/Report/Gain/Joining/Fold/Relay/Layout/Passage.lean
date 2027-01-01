module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage

/-! Transfer an actual inner bundle through a polynomial-scale ring.
The common table on the large box is unchanged, including for the
exterior reveal in the replacement estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet.Layout (inner outer budget)
open TreeJet.Entry (Bundle cost)
open scoped Classical

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    {m N j d B k : ℕ} {p : Site} {K : Channel (width m) A}
    {P : Kernel (↥(domain m j) → A) I}
    {r δ η : ℝ} {Q : Model (↥(domain m j) → A)}

theorem nested : TreeJet.Layout.inner m (j^N) d p ⊆ TreeJet.Layout.outer m (j^N) d p := by
  intro x hx
  unfold TreeJet.Layout.inner at hx
  unfold TreeJet.Layout.outer
  rw [Block.mem_move_box] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _))

set_option maxHeartbeats 800000 in
theorem Placed.passage (h : Placed m N j d p) (hc : Meet.Mixing.Interior K)
    (hB : budget m N ≤ B) (hq : Transferable K B j k r δ η Q)
    (v : Bundle K j (j * TreeJet.Entry.cost N j) ↑(TreeJet.Layout.inner m (j^N) d p) P) :
    Passage Q k r δ η ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc) P := by
  refine ⟨fun _ _ e => (h.sensor hc).bundle.reads e,
    fun _ _ e => v.reads fun i hi => e i (nested hi),
    fun o => sum_pos (fun x _ => mul_pos (Q.positive x) (UniqueCFT.Report.Law.positive _ o))
      univ_nonempty,fun V hv => ?_⟩
  obtain ⟨a⟩ : Nonempty A := inferInstance
  exact ⟨a,h.accurate hc hB v (reveal_outside a hv) hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
