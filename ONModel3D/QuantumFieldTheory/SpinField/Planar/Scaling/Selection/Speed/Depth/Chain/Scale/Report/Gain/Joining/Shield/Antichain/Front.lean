module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Bands

/-! When a row has been averaged, references to that row in earlier
inputs disappear entirely. Only external arguments of the kernels
and the unaveraged arguments of the test can remain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open UniqueCFT.Report (Law)

namespace Physical.TreeLaw

variable {I Ω : Type} {Y : I → Type} [∀ i, Fintype (Y i)] [Fintype I]
    {K : Ordered I Y Ω} {S V : Finset I} (σ : Ω) (w : ∀ i, Y i)

theorem front (h : ∀ i ∈ S, ∀ x y : (∀ i, Y i), (∀ j ∈ S ∪ V, x j = y j) →
      K.kernel i σ x = K.kernel i σ y)
    {f : (∀ i, Y i) → ℝ} (hf : Ordered.Uses (S ∪ V) f) :
    Ordered.Uses V (fun x => K.eval σ x S f) := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp only [empty_union,Ordered.eval_empty] at hf ⊢
      exact hf
    obtain ⟨i,hi,ht⟩ := exists_max_image S K.level hs
    have extend (x y : ∀ i, Y i) (he : ∀ j ∈ S.erase i ∪ V, x j = y j)
        (z : Y i) : ∀ j ∈ S ∪ V, Function.update x i z j = Function.update y i z j := by
      intro j hj
      by_cases hij : j = i
      · subst j
        simp only [Function.update_self]
      rw [Function.update_of_ne hij,Function.update_of_ne hij]
      exact he _ ((mem_union.mp hj).elim
        (fun h => mem_union_left _ (mem_erase.mpr ⟨hij,h⟩)) (mem_union_right _))
    have hk (j : I) (hj : j ∈ S) (x y : ∀ i, Y i) (he : ∀ j ∈ S.erase i ∪ V, x j = y j) :
        K.kernel j σ x = K.kernel j σ y := by
      have hh := h j hj _ _ (extend x y he (x i))
      rw [Function.update_eq_self] at hh
      refine hh.trans (K.earlier _ _ _ _ ?_)
      intro a ha
      exact Function.update_of_ne
        (fun he => ne_of_lt (lt_of_lt_of_le ha (ht j hj)) (congrArg K.level he)) ..
    simp_rw [fun x => K.remove σ x hi ht f]
    apply ih _ (erase_ssubset hi) (fun j hj => hk j (mem_erase.mp hj).2)
    intro x y he
    rw [Ordered.refresh,Ordered.refresh,hk i hi x y he]
    exact congrArg _ (funext fun z => hf _ _ (extend _ _ he z))

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
