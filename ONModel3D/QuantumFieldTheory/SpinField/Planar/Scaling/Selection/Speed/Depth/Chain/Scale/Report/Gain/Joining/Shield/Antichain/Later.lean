module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Support

/-! Read an antichain by contracting its live forest one genuine
layer at a time. A row already stopped is kept as a test input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

def future (A : Finset L.Index) (j : ℕ) :=
  (live A).filter fun i => j < i.val.1

def layer (A : Finset L.Index) (j : ℕ) :=
  (live A).filter fun i => i.val.1 = j

def registers (A : Finset L.Index) (j : ℕ) :=
  (live A).filter fun i => i.val.1 = j ∨ (i.val.1 < j ∧ Sum.inr i ∈ A)

def later (j : ℕ) (x : ↥L.nodes → B) :=
  (chain q K L).eval () x (future A j) (g ∘ stops A ha)

omit [Fintype B] in
theorem stopped_uses : Ordered.Uses (live A) (g ∘ stops A ha) := by
  intro x y he
  exact congrArg g (funext fun i => he _ (first_live
    (show Sum.inr (ha i.val i.property).choose ∈ A by
      rw [← (ha i.val i.property).choose_spec]; exact i.property)))

theorem later_zero [Nonempty B] (x : ↥L.leaf → B) :
    relay K (g ∘ stops A ha) x = later q K ha g 0 (fill x) := by
  have he : above L ∩ live A = future A 0 := by
    ext i
    simp only [above,future,mem_inter,mem_filter,mem_univ,true_and,Nat.pos_iff_ne_zero,and_comm]
  rw [relay_eq q,unused () _ (live_closed K q) (stopped_uses ha g),he]
  rfl

theorem later_step (j : ℕ) (x : ↥L.nodes → B) :
    later q K ha g j x =
      (chain q K L).eval () x (layer A (j+1)) (later q K ha g (j+1)) := by
  have he : future A j = layer A (j+1) ∪ future A (j+1) := by
    ext i
    simp only [future,layer,mem_filter,mem_union,← and_or_left]
    exact and_congr_right fun _ => by omega
  unfold later
  rw [he]
  refine bands () x ?_ _
  intro i hi l hl
  change i.val.1 < l.val.1
  rw [(mem_filter.mp hi).2]
  exact (mem_filter.mp hl).2

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
