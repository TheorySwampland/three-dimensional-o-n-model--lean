module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At each split, either two children already give
a binary tree or two supply disjoint sets of delayed second marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status Witness exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

variable [Fintype T]

def Win (G : Grid E) (B : Balls T E) (s : State T) (m n : ℕ) (z : E) (r : ℝ) : Prop :=
  ∃ w ∈ family G B m n z r, w.Found (2^m) s

def Delay (B : Balls T E) (s : State T) (m j : ℕ) (z : E) (r : ℝ) : Prop :=
  2^j ≤ (obstruct B s z r (m+j)).card

theorem Win.pair (hx : Win G B s m n x (r/256)) (hy : Win G B s m n y (r/256))
    (hr : 0 < r) (hc : Child G z r x) (hd : Child G z r y) (hf : Far r x y) :
    Win G B s m (n+1) z r := by
  obtain ⟨u,hu,hm⟩ := hx
  obtain ⟨v,hv,hn⟩ := hy
  exact ⟨merge u v,mem_family.mpr (.inr ⟨x,y,⟨hc,hd,hf⟩,u,hu,v,hv,rfl⟩),
    merge_found (separate hr hf hu hv).2 hm hn⟩

theorem Delay.pair (hx : Delay B s m j x (r/256)) (hy : Delay B s m j y (r/256))
    (hr : 0 < r) (hc : Child G z r x) (hd : Child G z r y) (hf : Far r x y) :
    Delay B s m (j+1) z r := by
  have hs := (box_obstruct B s x (r/256) (m+j)).separate
    (box_obstruct B s y (r/256) (m+j)) hf
  unfold Delay at *
  rw [pow_succ,Nat.mul_two,← Nat.add_assoc]
  refine (Nat.add_le_add hx hy).trans ?_
  rw [← card_union_of_disjoint hs]
  exact card_le_card (union_subset (obstruct_subset hc hr) (obstruct_subset hd hr))

theorem advance (h : Span B p z r) (hr : 0 < r) (hp : Marked s p)
    (hs : Ready B p s z r (j+1))
    (ih : ∀ x, Child G z r x → Span B p x (r/256) → Ready B p s x (r/256) j →
      Win G B s m n x (r/256) ∨ Delay B s m j x (r/256)) :
    Win G B s m (n+1) z r ∨ Delay B s m (j+1) z r := by
  by_cases h₀ : ∃ i ∈ eligible B z r 1, s i = .first
  · obtain ⟨i,hi,he⟩ := h₀
    left
    refine ⟨point i,mem_family.mpr (.inl (.inl ⟨i,hi,rfl⟩)),?_⟩
    simp [Witness.Found,point,he]
  obtain ⟨x,y,w,⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hw,hw'⟩,hxy,hxw,hyw⟩ := h.trio hr hs G
  have hh := fun i (hi : Child G z r i) (ht : Span B p i (r/256)) =>
    ih i hi ht (hs.advance hr hp h₀ hi)
  rcases hh x hx hx' with h₁|h₁ <;> rcases hh y hy hy' with h₂|h₂
  · exact .inl (h₁.pair h₂ hr hx hy hxy)
  · rcases hh w hw hw' with h₃|h₃
    · exact .inl (h₁.pair h₃ hr hx hw hxw)
    exact .inr (h₂.pair h₃ hr hy hw hyw)
  · rcases hh w hw hw' with h₃|h₃
    · exact .inl (h₂.pair h₃ hr hy hw hyw)
    exact .inr (h₁.pair h₃ hr hx hw hxw)
  exact .inr (h₁.pair h₂ hr hx hy hxy)

theorem Delay.group (h : Delay B s m m z r) : Win G B s m (n+1) z r := by
  refine ⟨Tree.group (eligible B z r (2*m)),mem_family.mpr (.inl (.inr rfl)),
    fun _ hi => (notMem_empty _ hi).elim,?_⟩
  simpa only [Tree.group,Nat.mul_one,two_mul,Delay,obstruct] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
