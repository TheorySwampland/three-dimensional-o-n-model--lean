module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Range
import Mathlib.Tactic.Linarith

/-! Expand the substituted cut program as a single functional in the distant span. All ordinary factors touching the variable are read in that span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Network.Flow.Mark.Source (Distinct visits list replace slot Degree)
open Speed.Depth.Radial.Magnetic.Word.Cut (Program)

variable {α β J : Type} [CommRing J] [Algebra ℝ J]
    (L : Space J →ₗ[J] J) (g : β → J)

theorem eval_distant {P : Program α β} {r : α} {f : α → Leg}
    (hd : Degree r P 1) (hc : ∀ i, ∀ z ∈ P.factors i, Guarded f r z) :
    ∃ V ∈ distant L, ∀ y, L (Source.value L (replace f r y) g P) = V y := by
  choose V hV hv using fun i => read_product L g (hd.factors i) (hc i)
  let a i := algebraMap ℝ J (P.weight i)
  refine ⟨∑ i, a i • V i,Submodule.sum_mem _ fun i _ => (distant L).smul_mem _ (hV i),
    fun y => ?_⟩
  rw [Source.finish,LinearMap.sum_apply]
  simp only [Program.finish,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← hv i y,Program.factors,Multiset.map_cons,Multiset.prod_cons,mul_assoc]

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ}
    (b : Book κ) (D : Module.End J (κ → J))

theorem eval_tagged (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hc : ClearAt F.protect F.ratio.val w t) (ht : Tree.Near F.protect F.ratio.val (.inl t))
    (hm : Sum.inl t ∈ Tree.nodes w) :
    ∃ V ∈ distant L, ∀ y, ∃ z, Tree.Evaluates F.protect F.ratio.val
      (b.rule L D F.ratio (replace id t y)) (Tree.nodes w) z ∧ L z = V y := by
  rw [← Tree.items_draw,Tree.mem_items] at hm
  obtain ⟨q,hq⟩ := hm
  cases q with
  | inr i => contradiction
  | inl q =>
    have he : (Tree.data w).1 q = t := Sum.inl.inj hq
    subst t
    have hv := valid_draw hf.one F.ratio_ge hf.ratio (P := kinds w) (fun _ => rfl) hw
    have hd : Degree (Sum.inl q) (b.code F w) 1 :=
      Source.once b.base b.inner b.outer hv (one_lt_two.trans_le (Book.bound hf)) hf.ratio q
    have hg (i) : ∀ z ∈ (b.code F w).factors i,
        Guarded (b.labels F.ratio (Tree.data w)) (.inl q) z := by
      intro z hz
      cases z with
      | inr _ => trivial
      | inl z =>
        obtain ⟨ε,hε⟩ := Geometry.margin b.inner b.outer
        have hs := hε.program b.base hv (Book.bound hf) hf.ratio b.small
        exact ⟨Source.distinct b.unit F.ratio.property hε.positive.le (hs.factors i _ hz),
          separated_word b hf hw hc ht rfl i hz⟩
    obtain ⟨V,hV,hg⟩ := eval_distant L (Book.key D) hd hg
    exact ⟨V,hV,fun y => ⟨_,
      (b.modified L D F.ratio (Tree.data w) (Tree.item_injective hf.one F.ratio_ge hw) q y).evaluates
        (one_lt_two.trans_le (Book.bound hf)) F.ratio_ge hf.ratio hw,hg y⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
