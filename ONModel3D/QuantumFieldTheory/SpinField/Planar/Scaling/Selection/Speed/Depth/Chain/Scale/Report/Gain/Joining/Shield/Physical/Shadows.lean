module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Retain

/-! Use all preceding rows for a batch lying above the price
layer. For a batch meeting or crossing that layer, omit just the
prices whose daughter subtrees meet a selected box. This works
for spatially varying depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical

variable {T : Type} {m k : ℕ} {L : Experiment.Layout m} {Z : Finset Site} {J : Finset T}

def earlier (L : Experiment.Layout m) (k : ℕ) := univ.filter fun i => L.level i ≤ k+1

def Covers (P : Finset L.Index) (k : ℕ) (x : Site) :=
  ∀ d, ∀ h : (k,L.down k x d) ∈ L.nodes, Sum.inr ⟨(k,L.down k x d),h⟩ ∈ P

theorem earlier_closed (L : Experiment.Layout m) (k : ℕ) : Closed (earlier L k) := by
  intro z hz d
  have h := (mem_filter.mp hz).2
  have := daughter_level (L := L) z d
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem earlier_covers (L : Experiment.Layout m) (k : ℕ) (x : Site) :
    Covers (earlier L k) k x :=
  fun _ _ => mem_filter.mpr ⟨mem_univ _,le_rfl⟩

structure Shadows (L : Experiment.Layout m) (k : ℕ) (Z : Finset Site) where
  sites : ↥Z → Finset L.Index
  closed : ∀ z, Closed (sites z)
  covers : ∀ z, Covers (sites z) k z.val

namespace Slice

variable (F : Slice L J) (G : Shadows L k Z)

theorem high (h : ∀ i ∈ J, k+1 ≤ F.cut i) :
    Partition F.bottom (F.before ∪ earlier L k) F.after := by
  refine F.extend (earlier_closed _ _) (disjoint_left.mpr ?_)
  intro x hx hy
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hy
  exact not_lt.mpr (((mem_filter.mp hx).2).trans (h i hi)) (mem_filter.mp hh).2

def removed :=
  J.biUnion fun i => univ.filter fun z => ¬ Disjoint (G.sites z) (F.marks i)

def kept := ((F.removed G)ᶜ).biUnion G.sites

theorem removed_count {n : ℕ}
    (h : ∀ i ∈ J, (univ.filter fun z => ¬ Disjoint (G.sites z) (F.marks i)).card ≤ n) :
    (F.removed G).card ≤ n * J.card := by
  refine card_biUnion_le.trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

theorem kept_covers {z : ↥Z} (hz : z ∉ F.removed G) :
    Covers (F.kept G) k z.val :=
  fun d h => mem_biUnion.mpr ⟨z,mem_compl.mpr hz,G.covers z d h⟩

theorem low : Partition F.bottom (F.before ∪ F.kept G) F.after := by
  refine F.extend ?_ (disjoint_left.mpr ?_)
  · intro z hz d
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨i,hi,G.closed i z hm d⟩
  intro x hx hy
  obtain ⟨z,hz,hg⟩ := mem_biUnion.mp hx
  obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hy
  exact mem_compl.mp hz (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,
    fun hd => disjoint_left.mp hd hg (mem_filter.mp hm).1⟩⟩)

end Slice

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
