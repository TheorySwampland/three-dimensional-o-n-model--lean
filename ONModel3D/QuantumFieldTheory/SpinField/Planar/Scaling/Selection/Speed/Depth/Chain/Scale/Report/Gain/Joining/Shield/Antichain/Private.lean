module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Overlay

/-! Replace unobserved later nodes by a dummy law. The signed
weight of the root vector is left untouched, so no positivity of
an individual expansion term is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m)

local instance (priority := 2000) nodeDecidable (L : Experiment.Layout m) :
    DecidableEq ↥L.nodes := fun x y => Classical.propDecidable (x = y)

def kept (A : Finset L.Index) :=
  univ.filter fun i : ↥L.nodes => i.val.1 = 0 ∨ i ∈ live A

def node (q : Law B) (K : Rules B m) (z : ↥L.nodes → B) : ↥L.nodes → Law B
  | ⟨(0,_),_⟩ => q
  | ⟨(j+1,v),h⟩ => K j v (successor z j v h)

def chain (q : Law B) (K : Rules B m) (L : Experiment.Layout m) :=
  show Ordered ↥L.nodes (fun _ => B) Unit from {
    level i := i.val.1
    kernel i _ z := node q K z i
    earlier := by
      rintro ⟨⟨_|j,v⟩,hv⟩ _ x y he
      · rfl
      exact congrArg (K j v) (funext fun d =>
        he ⟨(j,L.down j v d),L.closed j v hv d⟩ (Nat.lt_succ_self _)) }

def trim (q : Law B) (K : Rules B m) (A : Finset L.Index) :=
  show Ordered ↥L.nodes (fun _ => B) Unit from {
    level i := i.val.1
    kernel i _ z := if i ∈ kept A then node q K z i else q
    earlier := by
      intro i s x y he
      split
      · exact (chain q K L).earlier i s x y he
      rfl }

theorem live_kept {i : ↥L.nodes} (hi : i ∈ live A) : i ∈ kept A :=
  mem_filter.mpr ⟨mem_univ _,Or.inr hi⟩

theorem kept_chain : (chain q K L).Closed (kept A) := by
  rintro _ ⟨⟨_|j,v⟩,hv⟩ hi x y he
  · rfl
  have hh : (⟨(j+1,v),hv⟩ : ↥L.nodes) ∈ live A :=
    (mem_filter.mp hi).2.resolve_left (Nat.succ_ne_zero _)
  refine congrArg (K j v) (funext fun d =>
    he ⟨(j,L.down j v d),L.closed j v hv d⟩ (live_kept (child_live (d := d) hh rfl)))

theorem kept_trim : (trim q K A).Closed (kept A) := by
  intro s i hi x y he
  simp only [trim,ite_eq_left hi]
  exact kept_chain q K s i hi _ _ he

variable [Nonempty B]

theorem prune (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
    (W : (↥L.leaf → B) → ℝ) :
    ((chain q K L).law ()).mean (fun z => W (cohort z) * g (stops A ha z)) =
      ((trim q K A).law ()).mean (fun z => W (cohort z) * g (stops A ha z)) := by
  refine Ordered.local_change (K := chain q K L) (J := trim q K A)
    rfl (kept_chain q K) (kept_trim q K) ?_ ?_
  · intro i hi
    funext z
    exact (ite_eq_left hi).symm
  intro x y he
  refine congrArg₂ (· * ·) (congrArg W (funext fun i => he (first L i)
    (mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩))) (congrArg g ?_)
  exact funext fun i => he _ (live_kept (first_live
    (show Sum.inr (ha i.val i.property).choose ∈ A by
      rw [← (ha i.val i.property).choose_spec]; exact i.property)))

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
