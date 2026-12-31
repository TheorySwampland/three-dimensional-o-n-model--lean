module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Support

/-! Only factors in intersecting subtrees are removed. Every
earlier row carrying part of the stopped test is disjoint from
the retained price inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {m k : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    {T : Type} {I : Finset T}

theorem below_subset {A : Finset L.Index} {x : L.Index} (h : Closed A) (hx : x ∈ A) :
    below L x ⊆ A :=
  fun _ hy => mem_below.mp hy _ h hx

theorem prices_disjoint (hl : L.Separate) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    Pairwise fun i j => Disjoint ((shadows hz).sites i) ((shadows hz).sites j) := by
  refine below_pairwise (f := root hz) hl ?_ (fun _ _ => rfl)
  exact fun _ _ he => Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj he)))

namespace Slice

variable (F : Slice L I) (G : Shadows L k Z)

theorem disjoint_bottom (hl : L.Separate) :
    (F.bottom : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j) := by
  intro i hi j hj he
  obtain ⟨x,hx,hu⟩ := mem_biUnion.mp hi
  obtain ⟨y,hy,hv⟩ := mem_biUnion.mp hj
  obtain ⟨hm,h₁⟩ := mem_filter.mp hu
  obtain ⟨hn,h₂⟩ := mem_filter.mp hv
  by_cases h : x = y
  · subst y
    exact below_apart hl (h₁.trans h₂.symm) he
  exact (F.separate hx hy h).mono
    (below_subset (F.closed x hx) hm) (below_subset (F.closed y hy) hn)

theorem disjoint_prices : Disjoint F.before (F.kept G) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,hv⟩ := mem_biUnion.mp hy
  exact mem_compl.mp hz (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,
    fun hd => disjoint_left.mp hd hv (mem_filter.mp hu).1⟩⟩)

theorem kept_closed : Closed (F.kept G) := by
  intro z hz d
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨i,hi,G.closed i z ht d⟩

end Slice

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
