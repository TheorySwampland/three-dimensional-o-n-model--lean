module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Inside

/-! Eliminating the later rows cannot introduce dependence on any
cohort letter outside the live forest. This allows the outer cells
to remain part of the exterior observable. -/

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

variable [Fintype B] (K : Rules B m)

theorem live_closed (q : Law B) : (chain q K L).Closed (live A) := by
  rintro _ ⟨⟨_|j,v⟩,hv⟩ hi x y he
  · rfl
  exact congrArg (K j v) (funext fun d =>
    he ⟨(j,L.down j v d),L.closed j v hv d⟩ (child_live (d := d) hi rfl))

theorem private_support (q : Law B) (S : Finset ↥L.nodes)
    {f : (↥L.nodes → B) → ℝ} (hf : Ordered.Uses (live A) f) :
    Ordered.Uses (live A) (fun w => (chain q K L).eval () w S f) := by
  intro x y he
  dsimp only
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [Ordered.eval_empty,Ordered.eval_empty]
      exact hf _ _ he
    obtain ⟨j,hj,ht⟩ := exists_max_image S (chain q K L).level hs
    rw [Ordered.remove _ _ _ hj ht,Ordered.remove _ _ y hj ht]
    exact ih _ (erase_ssubset hj) ((live_closed K q).refresh hf () j)

variable [Nonempty B] {s : ℕ}

theorem support (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (hi : Stationary.Interior A s) (g : (↥A → B) → ℝ)
    {x y : ↥L.leaf → B} (he : ∀ i, i.val ∈ box s → x i = y i) :
    relay K (g ∘ stops A ha) x = relay K (g ∘ stops A ha) y := by
  let q := K 0 0 Classical.ofNonempty
  rw [relay_eq q,relay_eq q]
  refine private_support (A := A) K q _ ?_ _ _ ?_
  · intro z w hz
    exact congrArg g (funext fun i => hz _ (first_live
      (show Sum.inr (ha i.val i.property).choose ∈ A by
        rw [← (ha i.val i.property).choose_spec]; exact i.property)))
  rintro ⟨⟨_|j,v⟩,hv⟩ hv'
  · let i : ↥L.leaf := ⟨v,(L.base v).mp hv⟩
    exact he i (hi i hv')
  rfl

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
