module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Barrier.Cut

/-! After the two measurements, pay for the shorter piece using
the original gap, and the longer piece using the width of the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier

open MeasureTheory
open scoped Classical
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)


variable {U A B : Finset Sweep.Site} {S : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {C P D L : ℝ}

theorem charge (h : Frame U S ω C P D L) (hl : Law U S)
    (hc : 0 ≤ C) (hd : 0 < D) (hp : D ≤ P) (hL : 3*P ≤ L)
    (ha : A ⊆ U) (hb : B ⊆ U)
    (hx : ∀ i ∈ A, -L ≤ (position ω i).re ∧ (position ω i).re ≤ -D ∧ |(position ω i).im| ≤ P)
    (hy : ∀ i ∈ B, 0 ≤ (position ω i).re) :
    info S ∅ A B ≤ cost C P D L := by
  let G := shield ω U A P
  let E := seam ω A P
  let Z := G ∪ E
  let N := A.filter fun i => -2*P < (position ω i).re
  let F := A.filter fun i => (position ω i).re < -3*P
  have hP := hd.trans_le hp
  have hg : G ⊆ U := filter_subset .. |>.trans sdiff_subset
  have he : E ⊆ A := filter_subset ..
  have hz : Z ⊆ U := union_subset hg (he.trans ha)
  have hdis : Disjoint G A := (disjoint_sdiff_self_left : Disjoint (U \ A) A).mono_left
    (filter_subset ..)
  have hcut : A \ E = N ∪ F := by
    ext i
    simp only [E, seam, N, F, mem_sdiff, mem_filter,mem_union]
    grind
  have hsub : N ∪ F ⊆ U \ Z := by rw [← hcut]; unfold Z; grind [Finset.disjoint_left]
  have hnf : Disjoint N F := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    linarith only [hP,(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  have hab : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj => by
    linarith only [hd,(hx i hi).2.1,hy i hj]
  have hgb : Disjoint G B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    linarith only [hP,(mem_filter.mp hi).2.2.1,hy i hj]
  have hb' : B ⊆ U \ Z := by unfold Z; grind [Finset.disjoint_left]
  have hn := h.left hz (show N ⊆ U \ Z from subset_union_left.trans hsub)
    hb' (hab.mono_left (filter_subset ..))
    (by
      intro i hi
      obtain ⟨ha,hl⟩ := mem_filter.mp hi
      obtain ⟨_,hr,ht⟩ := hx i ha
      exact ⟨hl.le,by linarith only [hr],(abs_le.mp ht).1,by linarith only [(abs_le.mp ht).2]⟩)
    (fun i hi => Or.inr (Or.inl (by linarith only [hy i hi])))
  have hf := h.right hz (show F ⊆ U \ Z from subset_union_right.trans hsub)
    (union_subset (show N ⊆ U \ Z from subset_union_left.trans hsub) hb')
    (disjoint_union_right.mpr ⟨hnf.symm,hab.mono_left (filter_subset ..)⟩)
    (by
      intro i hi
      obtain ⟨ha,hr⟩ := mem_filter.mp hi
      obtain ⟨hl,_,ht⟩ := hx i ha
      exact ⟨hl,by linarith only [hr],(abs_le.mp ht).1,by linarith only [(abs_le.mp ht).2]⟩)
    (by
      intro i hi
      refine Or.inr (Or.inl ?_)
      rcases mem_union.mp hi with hm | hm
      · linarith only [(mem_filter.mp hm).2]
      linarith only [hP,hy i hm])
  have hbnd : max (L-3*P) (2*P) ≤ L := max_le (by linarith) (by linarith)
  have hf' := hf.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_right hbnd hP.le) _) hc)
  rw [max_eq_right (by linarith only [hd])] at hn
  have hstep := before h hl hd hp ha hb hx hy
  rw [show A \ seam ω A P = N ∪ F from hcut] at hstep
  change info S ∅ A B ≤ info S Z (N ∪ F) B + 11*C at hstep
  unfold cost
  linarith only [hstep, split hl hz (B := B) hnf,hn,hf']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier
end
