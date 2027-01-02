module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Nesting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Self

/-! A single bottom letter can be tested directly on the thick
report. Both the empty and arbitrary exterior experiments use the
same transfer inequality on the larger observation box. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Restore.Terminal (point_mem point_near)
open scoped Classical

variable {A I J : Type} [Fintype A] [Nonempty A] [Fintype I] [Fintype J]
    {m N j d B k : ℕ} {p : Site} {K : Channel (width m) A}
    (h : Layout.Placed m N j d p) (hc : Meet.Mixing.Interior K)
    (hB : TreeJet.Layout.budget m N ≤ B)
    {Q : Model (↥(Layout.domain m j) → A)} {s δ η : ℝ}
    (hq : Transferable K B j k s δ η Q)

structure Tested {V : Finset Site} (Q : Model (↥V → A)) (T : Kernel (↥V → A) J)
    (P : Kernel (↥V → A) I) (D : Set Site) (k : ℕ) (s δ η : ℝ) : Prop where
  passage : Passage Q k s δ η D T P
  self : Q.Accurate T P (Expense.empty _) k s δ η

local notation "S" => Layout.domain m j
local notation "U" => TreeJet.Layout.inner m (j^N) d p
local notation "D" => TreeJet.Layout.outer m (j^N) d p
local notation "X" => (↥S → A)
local notation "P" => Expense.pointKernel A (Subtype.mk p (point_mem h))
local notation "T" => h.sample hc

include hB hq

set_option maxHeartbeats 1000000 in
theorem point_test :
    Tested Q T P ↑D k s δ η := by
  have hh {O : Type} [Fintype O] {V : Kernel X O} (he : V.Uses (D : Set Site)ᶜ) :
      Q.Accurate T P V k s δ η := by
    have hj : j ≤ B*j := Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hB; omega)
    obtain ⟨hr,hu⟩ := h.parameters hB
    have hg := (h.sensor hc).bundle.sensed
    refine hq (a := (h.sensor hc).within) ⟨Layout.domain_bound hB,h.degree.1,h.length.trans hj,
      hr,hu,⟨(P).privateLaw,V.privateLaw,?_,?_⟩,
      ⟨j,hj,hg.widen (Entry.cost_le hB h.large)⟩,⟨j,hj,?_⟩⟩
    · intro y z e
      apply point_near h A _ _
      exact fun i hi => e i (mem_box_norm.mpr ((Block.mem_move_box _ _ _).mp hi))
    · intro y z e
      exact he y z fun i hi => e i fun hf => hi ((Block.mem_move_box _ _ _).mpr (mem_box_norm.mp hf))
    have hp : 1 ≤ Entry.cost N j := one_le_pow₀ h.positive
    exact Expense.point_sensed hg _ ((Nat.add_le_add (Nat.le_mul_of_pos_left _ h.positive)
      (hp.trans (Nat.le_mul_of_pos_left _ h.positive))).trans
        (Entry.paired hB h.large))
  refine ⟨⟨(h.sensor hc).uses,(point_near h A).mono (coe_subset.mpr Layout.nested),?_,?_⟩,
    hh (Expense.empty_uses _)⟩
  · exact fun o => sum_pos (fun x _ => mul_pos (Q.positive x) (UniqueCFT.Report.Law.positive _ o))
      univ_nonempty
  intro V hv
  obtain ⟨a⟩ : Nonempty A := inferInstance
  exact ⟨a,hh (reveal_outside a hv)⟩

theorem bundle_test {V : Kernel X I}
    (v : Entry.Bundle K j (j*Entry.cost N j) ↑U V) : Tested Q T V ↑D k s δ η :=
  ⟨h.passage hc hB hq v,h.accurate hc hB (V := Expense.empty X) v (fun _ _ _ => rfl) hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
