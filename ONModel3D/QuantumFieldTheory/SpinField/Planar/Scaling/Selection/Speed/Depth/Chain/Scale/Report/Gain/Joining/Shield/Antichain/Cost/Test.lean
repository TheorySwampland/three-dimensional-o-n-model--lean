module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Required
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Center

/-! A pending test depends only on the current stops and the core inputs of the next live parents. Compute its genuine conditional law on precisely those parents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter.Physical.TreeLaw
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Recovery.Layer.Band.Tree (child child_mem)
open Letter.Period.Magnetic.Packing (Grid)
open Calibration.Parent (Central address)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {V : Finset Site} {J : Finset (Grid m)}
    {B : Type} [Fintype B] (q : Law B) (K : Rules B m)
    (hA : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

set_option maxHeartbeats 800000

omit [Fintype B] in
theorem covered_interest : CoversLayer A i (interest A i) :=
  fun _ hx => mem_image_of_mem _ hx

omit [Fintype B] in
theorem interest_sub (h : CoversLayer A i V) : interest A i ⊆ V := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact h _ hi

theorem waiting_core (hr : ∀ y, L.Regular (j+1) y)
    (hc : ∀ y ∈ interest A (j+1), Central J (K j y))
    (hv : ∀ y : ↥(interest A (j+1)), ∀ d, child m y.val d ∈ V)
    (z : ↥L.nodes → B) {x y : ↥V → B}
    (he : ∀ a : ↥V, a.val ∈ required J A j → x a = y a) :
    waiting q K hA g j z x = waiting q K hA g j z y := by
  have hs := freeze_uses (A := A) (j := j) z (x := x) (y := y)
    (fun a h => he a (mem_union_left _ h))
  have hf : rowAt K j hv x = rowAt K j hv y := by
    funext b
    refine hc b.val b.property _ _ (fun d hd => ?_)
    exact he _ (mem_union_right _ (mem_biUnion.mpr ⟨b.val,b.property,mem_image_of_mem _ hd⟩))
  rw [waiting_next q K hA g covered_interest hr hv z x,
    waiting_next q K hA g covered_interest hr hv z y,hs,hf]

theorem waiting_last (hj : ∀ a ∈ live A, a.val.1 ≤ j) (z : ↥L.nodes → B)
    {x y : ↥V → B} (he : ∀ a : ↥V, a.val ∈ required J A j → x a = y a) :
    waiting q K hA g j z x = waiting q K hA g j z y := by
  rw [waiting,waiting,later_end q K hA g j hj,later_end q K hA g j hj]
  refine congrArg g (funext fun a => ?_)
  let b := (hA a.val a.property).choose
  have hb : Sum.inr b ∈ A := (hA a.val a.property).choose_spec ▸ a.property
  change overwrite j z x b = overwrite j z y b
  unfold overwrite
  split
  next h =>
    exact he _ (mem_union_left _ ((sites_iff _).mpr ⟨b,hb,Prod.ext h.1 rfl⟩))
  exact rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
