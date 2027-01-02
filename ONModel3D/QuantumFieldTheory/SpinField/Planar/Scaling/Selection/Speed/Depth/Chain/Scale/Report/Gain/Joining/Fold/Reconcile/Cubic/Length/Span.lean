module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Piece

/-! Control the length of each free or closed ordinary word separately.
A newly closed word leaves no open legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Length

open Finset Cut
open scoped Classical

variable {α β : Type} {P Q : Program α β} {m n b B L : ℕ} {H : ℝ}

structure Span (P : Program α β) (m b : ℕ) : Prop where
  free : ∀ i, (P.free i).card ≤ m
  closed : ∀ i w, Sum.inl w ∈ P.done i → w.card ≤ b

namespace Span

theorem word (w : Multiset α) : Span (Program.word (β := β) w) w.card b :=
  ⟨fun _ => le_rfl,fun _ _ h => (Multiset.notMem_zero _ h).elim⟩

theorem gate (y : β) : Span (Program.gate (α := α) y) 0 b := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro i w h
  simp [Program.gate] at h

theorem budget (h : P.Budget L H) : Span P L L := by
  refine ⟨fun i => (Nat.le_add_right _ _).trans (h.count i),?_⟩
  intro i w hw
  obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem hw
  have hi := h.count i
  rw [Program.size,hv,Multiset.map_cons,Multiset.sum_cons,Cut.length] at hi
  omega

theorem mono (h : Span P m b) (hm : m ≤ n) (hb : b ≤ B) : Span P n B :=
  ⟨fun i => (h.free i).trans hm,fun i w hw => (h.closed i w hw).trans hb⟩

theorem close (h : Span P m b) (hm : m ≤ b) : Span P.close 0 b := by
  refine ⟨fun _ => le_rfl,?_⟩
  intro i w hw
  rcases Multiset.mem_cons.mp hw with he|he
  · obtain rfl := Sum.inl.inj he
    exact (h.free i).trans hm
  exact h.closed i w he

theorem mul (h : Span P m b) (g : Span Q n b) : Span (P.mul Q) (m+n) b := by
  refine ⟨fun i => ?_,?_⟩
  · exact (Multiset.card_add ..).trans_le (Nat.add_le_add (h.free i.1) (g.free i.2))
  intro i w hw
  exact (Multiset.mem_add.mp hw).elim (h.closed i.1 w) (g.closed i.2 w)

theorem sub (h : Span P m b) (g : Span Q m b) : Span (P.sub Q) m b := by
  constructor
  · rintro (i|i)
    · exact h.free i
    exact g.free i
  rintro (i|i)
  · exact h.closed i
  exact g.closed i

theorem combine {ι : Type} [Fintype ι] {p : ι → Program α β} (u : ι → ℝ)
    (h : ∀ i, Span (p i) m b) : Span (Program.combine u p) m b :=
  ⟨fun i => (h i.1).free i.2,fun i => (h i.1).closed i.2⟩

theorem factor (h : Span P m b) (hm : m ≤ b) (i : P.I)
    {w : Multiset α} (hw : Sum.inl w ∈ P.factors i) : w.card ≤ b := by
  rcases Multiset.mem_cons.mp hw with he|he
  · obtain rfl := Sum.inl.inj he
    exact (h.free i).trans hm
  exact h.closed i w he

end Span

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Length
end
