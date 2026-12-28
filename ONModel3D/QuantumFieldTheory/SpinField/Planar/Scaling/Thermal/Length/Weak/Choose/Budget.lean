module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Prefix

/-! Upper and lower budgets for the same selected set. The bound
on the extra cost of a final step applies to every path. The lower
bound uses only a path which reaches the prescribed threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian

namespace Choose

variable {I α : Type} {Z : Finset α} {f : α → ℝ} {A B : α → I → Prop} {Q J C : ℝ}

theorem picked_upper (hf : ∀ z, 0 ≤ f z) (hQ : 0 < Q) (hJ : 0 ≤ J)
    (h : ∀ i : I, total Z f A [i] ≤ J) (w : List I) :
    (∑ z ∈ picked Z f A Q w, f z) ≤ Q + J := by
  classical
  by_cases hw : Q ≤ total Z f A w
  · obtain ⟨u,x,hp,hl,hu⟩ := crossing hQ hw
    have hs : seen Z A (u ++ [x]) ⊆ seen Z A u ∪ seen Z A [x] := by
      intro z hz
      obtain ⟨hz',i,hi,h'⟩ := Finset.mem_filter.mp hz
      apply Finset.mem_union.mpr
      rcases List.mem_append.mp hi with hi|hi
      · exact .inl (Finset.mem_filter.mpr ⟨hz',i,hi,h'⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨hz',i,hi,h'⟩)
    rw [picked_prefix hf hp hl hu]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => hf z)).trans ?_
    refine le_trans ?_ (add_le_add hl.le (h x))
    rw [total,total,← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => hf z)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (picked_seen Q) (fun z _ _ => hf z)).trans
      ((lt_of_not_ge hw).le.trans (le_add_of_nonneg_right hJ))

theorem useful_lower (hf : ∀ z, 0 ≤ f z) (hQ : 0 < Q) (hC : 0 ≤ C)
    (hs : ∀ z i, B z i → A z i)
    (h : ∀ w, total Z f A w ≤ C * total Z f B w + Q/2)
    {w : List I} (hw : Q ≤ total Z f A w) :
    Q ≤ 2*C * ∑ z ∈ useful Z f A Q B w, f z := by
  classical
  obtain ⟨u,x,hp,hl,hu⟩ := crossing hQ hw
  have hsub : seen Z B (u ++ [x]) ⊆ useful Z f A Q B w := by
    intro z hz
    obtain ⟨hz',i,hi,h'⟩ := Finset.mem_filter.mp hz
    apply Finset.mem_filter.mpr
    rw [picked_prefix hf hp hl hu]
    exact ⟨Finset.mem_filter.mpr ⟨hz',i,hi,hs z i h'⟩,i,hp.subset hi,h'⟩
  have hd : total Z f B (u ++ [x]) ≤ ∑ z ∈ useful Z f A Q B w, f z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hf z
  linarith only [hu.trans (h _),mul_le_mul_of_nonneg_left hd hC]

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
