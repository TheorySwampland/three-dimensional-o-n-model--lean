module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Relay

/-! Two exact identities for row elimination. Remove unused rows
from any partial evaluation and split a later group off a lower one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open UniqueCFT.Report (Law)

namespace Physical.TreeLaw

variable {I Ω : Type} {Y : I → Type} [∀ i, Fintype (Y i)] [Fintype I]
    {K : Ordered I Y Ω} {S V : Finset I} (σ : Ω) (w : ∀ i, Y i)

theorem unused {f : (∀ i, Y i) → ℝ} (hv : K.Closed V) (hf : Ordered.Uses V f)
    (S : Finset I) :
    K.eval σ w S f = K.eval σ w (S ∩ V) f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [empty_inter]
    obtain ⟨i,hi,ht⟩ := exists_max_image S K.level hs
    rw [K.remove σ w hi ht,ih _ (erase_ssubset hi) (hv.refresh hf σ i)]
    have he : S.erase i ∩ V = (S ∩ V).erase i := by
      ext
      simp only [mem_erase,mem_inter,and_assoc]
    rw [he]
    by_cases hh : i ∈ V
    · exact (K.remove σ w (mem_inter.mpr ⟨hi,hh⟩) (fun j hj => ht j (mem_inter.mp hj).1) f).symm
    rw [hf.outside hh,erase_eq_of_notMem (fun h => hh (mem_inter.mp h).2)]

theorem bands_disjoint (hd : Disjoint S V) (h : ∀ i ∈ S, ∀ j ∈ V, K.level i ≤ K.level j)
    (f : (∀ i, Y i) → ℝ) :
    K.eval σ w (S ∪ V) f = K.eval σ w S (fun x => K.eval σ x V f) := by
  induction V using Finset.strongInductionOn generalizing f with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hv
    · simp only [union_empty,Ordered.eval_empty]
    obtain ⟨i,hi,ht⟩ := exists_max_image V K.level hv
    have hh : ∀ j ∈ S ∪ V, K.level j ≤ K.level i := by
      intro j hj
      exact (mem_union.mp hj).elim (fun hj => h _ hj _ hi) (ht _)
    have hs : i ∉ S := fun his => disjoint_left.mp hd his hi
    have he : (S ∪ V).erase i = S ∪ V.erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hs]
      simp [hj]
    rw [K.remove σ w (mem_union_right S hi) hh,he,ih _ (erase_ssubset hi) (hd.mono_right (erase_subset _ _))
      (fun j hj l hl => h j hj l (mem_erase.mp hl).2)]
    exact congrArg _ (funext fun x => (K.remove σ x hi ht f).symm)

theorem bands (h : ∀ i ∈ S, ∀ j ∈ V, K.level i < K.level j)
    (f : (∀ i, Y i) → ℝ) :
    K.eval σ w (S ∪ V) f = K.eval σ w S (fun x => K.eval σ x V f) :=
  bands_disjoint σ w (disjoint_left.mpr fun _ hi hj => lt_irrefl _ (h _ hi _ hj))
    (fun _ hi _ hj => (h _ hi _ hj).le) f

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
