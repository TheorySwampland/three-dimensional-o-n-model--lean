module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Depends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Array

/-! Contract any specified set of live parent rows first. All
other rows, including rows at the same height, stay in the rest. -/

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

variable {j : ℕ} {S : Finset ↥L.nodes}

def children (S : Finset ↥L.nodes) :=
  univ.filter fun l : ↥L.nodes => ∃ i ∈ S, ∃ d, daughter L i d = Sum.inr l

def rest (j : ℕ) (S : Finset ↥L.nodes) (w : ↥L.nodes → B) :=
  (chain q K L).eval () w (future A j \ S) (g ∘ stops A ha)

def channels (S : Finset ↥L.nodes) (w : ↥L.nodes → B) :=
  Law.array fun i : ↥S => node q K w i.val

theorem portion (hs : S ⊆ layer A (j+1)) (w : ↥L.nodes → B) :
    later q K ha g j w =
      (channels q K S w).mean (rest q K ha g j S ∘ plug S w) := by
  have h₁ : S ⊆ future A j := by
    intro i hi
    obtain ⟨hu,hh⟩ := mem_filter.mp (hs hi)
    exact mem_filter.mpr ⟨hu,hh.symm ▸ Nat.lt_succ_self j⟩
  have hd : Disjoint S (future A j \ S) :=
    disjoint_left.mpr fun _ hi hl => (mem_sdiff.mp hl).2 hi
  have hh (i) (hi : i ∈ S) : (chain q K L).level i = j+1 := (mem_filter.mp (hs hi)).2
  have ht (i) (hi : i ∈ S) (l) (hl : l ∈ future A j \ S) :
      (chain q K L).level i ≤ (chain q K L).level l := by
    rw [hh i hi]
    exact (mem_filter.mp (mem_sdiff.mp hl).1).2
  have he : S ∪ (future A j \ S) = future A j := by
    ext i
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (@h₁ i) And.left,fun h => or_iff_not_imp_left.mpr fun hn => ⟨h,hn⟩⟩
  rw [later,← he,bands_disjoint () w hd ht,eval_array _ _ _ hh]
  rfl

theorem channels_same {w v : ↥L.nodes → B}
    (h : ∀ i ∈ children S, w i = v i) : channels q K S w = channels q K S v := by
  unfold channels
  refine congrArg Law.array (funext ?_)
  rintro ⟨⟨⟨_|l,y⟩,hy⟩,hi⟩
  · rfl
  exact congrArg (K l y) (funext fun d =>
    h ⟨(l,L.down l y d),L.closed l y hy d⟩
      (mem_filter.mpr ⟨mem_univ _,_,hi,d,rfl⟩))

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
