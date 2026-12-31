module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Descent

/-! A price that meets a probe tree contains either its own root
inside the tree or a mother of the probe. Follow a highest common
row. This counts prices without an estimate on the total number
of rows below any one mother. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Layer (Spot)

namespace Physical

variable {m k n : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    (h : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)

def root (z : ↥Z) : L.Index := .inr ⟨(k+1,z.val),h _ z.property⟩

def shadows : Shadows L k Z where
  sites z := below L (root h z)
  closed _ := below_closed _ _
  covers z d _ := mem_filter.mpr ⟨mem_univ _,Descends.step (z := ⟨(k+1,z.val),h _ z.property⟩)
    d Descends.first⟩

def charged (q : Spot L n) (k : ℕ) :=
  q.mothers ∪ q.tree.filter fun i => L.level i = k+2

theorem payment {q : Spot L n} {z : ↥Z}
    (hm : ¬ Disjoint ((shadows h).sites z) q.tree) :
    ∃ x ∈ charged q k, x ∈ (shadows h).sites z := by
  let V := (shadows h).sites z ∩ q.tree
  have hn : V.Nonempty := by
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hm
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  obtain ⟨x,hx,he⟩ := exists_max_image V L.level hn
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  refine ⟨x,?_,h₁⟩
  have hd : Descends L (root h z) x := (mem_filter.mp h₁).2
  cases hd with
  | first => exact mem_union_right _ (mem_filter.mpr ⟨h₂,rfl⟩)
  | @step i d hi =>
    have hn : Sum.inr i ∉ q.tree := by
      intro ht
      have hl := he (.inr i) (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,ht⟩)
      have := daughter_level i d
      omega
    exact mem_union_left _ (q.entry (.inr i) hn _ (mem_image.mpr ⟨d,mem_univ _,rfl⟩) h₂)

theorem charge_count (hl : L.Separate) (q : Spot L n) :
    (univ.filter fun z => ¬ Disjoint ((shadows h).sites z) q.tree).card ≤
      q.mothers.card + (q.tree.filter fun i => L.level i = k+2).card := by
  let I := univ.filter fun z => ¬ Disjoint ((shadows h).sites z) q.tree
  choose f hf hg using fun z : ↥I => payment h (mem_filter.mp z.property).2
  let g : ↥I → ↥(charged q k) := fun z => ⟨f z,hf z⟩
  have hi : Function.Injective g := by
    intro y z he
    have hu : f y = f z := congrArg Subtype.val he
    have hy := hg y
    rw [hu] at hy
    have hr : root h y.val = root h z.val :=
      Descends.unique hl (mem_filter.mp hy).2 (mem_filter.mp (hg z)).2 rfl
    exact Subtype.ext (Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj hr))))
  have hc := Fintype.card_le_of_injective g hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.trans (card_union_le _ _)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
