module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Barrier.Frame

/-! A strip of length L to the left of a gap of size D is cut once
at the intermediate distance P. Both vertical edges of the cut
are shielded before it is measured. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier

open Filter MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition Finset
open Window.Pulse.Tube (Box)
open Window.Pulse.Tube.Box (Bound)
open scoped Classical


variable {U A B : Finset Sweep.Site} {S : Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {ω : Circle × ℂ} {C P D L : ℝ}

def shield (ω : Circle × ℂ) (U A : Finset Sweep.Site) (P : ℝ) :=
  (U \ A).filter fun i => InRectangle (-4*P) (-2*P) (3*P) (4*P) (position ω i)

def seam (ω : Circle × ℂ) (A : Finset Sweep.Site) (P : ℝ) :=
  A.filter fun i => -3*P ≤ (position ω i).re ∧ (position ω i).re ≤ -2*P

def cost (C P D L : ℝ) := C * (13 + 2*P / D + L / P)

theorem before (h : Frame U S ω C P D L) (hl : Law U S)
    (hd : 0 < D) (hp : D ≤ P)
    (ha : A ⊆ U) (hb : B ⊆ U)
    (hx : ∀ i ∈ A, -L ≤ (position ω i).re ∧ (position ω i).re ≤ -D ∧ |(position ω i).im| ≤ P)
    (hy : ∀ i ∈ B, 0 ≤ (position ω i).re) :
    info S ∅ A B ≤ info S (shield ω U A P ∪ seam ω A P) (A \ seam ω A P) B + 11*C := by
  let G := shield ω U A P
  let E := seam ω A P
  have hP := hd.trans_le hp
  have hg : G ⊆ U := filter_subset .. |>.trans sdiff_subset
  have he : E ⊆ A := filter_subset ..
  have ha' : Disjoint G A := (disjoint_sdiff_self_left : Disjoint (U \ A) A).mono_left
    (filter_subset ..)
  have hb' : Disjoint G B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hu := (mem_filter.mp hi).2.2.1
    linarith only [hP,hu,hy i hj]
  have hh : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj => by
    linarith only [hd,(hx i hi).2.1,hy i hj]
  have h₁ := h.guard (empty_subset U) (show G ⊆ U \ ∅ by simpa using hg)
    (show B ⊆ U \ ∅ by simpa using hb) hb' (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => Or.inr (Or.inl (by linarith only [hy i hi])))
  have ho : U \ (G ∪ A) ⊆ U \ G := by grind
  have h₂ := h.cut hg (show E ⊆ U \ G by grind [Finset.disjoint_left]) ho
    (disjoint_sdiff_self_right.mono_left (he.trans subset_union_right))
    (by
      intro i hi
      obtain ⟨hm,hlo,hup⟩ := mem_filter.mp hi
      obtain ⟨hb₁,hb₂⟩ := abs_le.mp (hx i hm).2.2
      exact ⟨hlo,by linarith only [hup],hb₁,by linarith only [hb₂]⟩)
    (by
      intro i hi
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
      by_contra hno
      apply hn
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun ha => hn (mem_union_right _ ha)⟩,?_⟩
      unfold Outside at hno
      push Not at hno
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hno
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
  rw [max_eq_right (by linarith only [hP]),mul_div_cancel_right₀ _ hP.ne'] at h₁
  rw [max_eq_right (by linarith only [hP]),mul_div_cancel_right₀ _ hP.ne'] at h₂
  exact (record hl ha hb hh hg ha' hb' he).trans (by
    change info S (G ∪ E) (A \ E) B + 2 * info S G E (U \ (G ∪ A)) + info S ∅ G B ≤
      info S (G ∪ E) (A \ E) B + 11*C
    linarith only [h₁,h₂])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Barrier
end
