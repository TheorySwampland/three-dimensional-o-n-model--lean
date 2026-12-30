module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Loop

/-! The two finite recurrences and the leading radial terms of a compressed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ

section
variable {R : Type} [CommRing R] [Algebra ℝ R]

/-- The residue after subtracting a pure radial term is bounded at
every nonnegative degree. -/
def Leading (a : R) (x : ℤ → R) (p : R) : Prop :=
  WeakBound fun n : ℕ => x n - a^n * p

theorem Leading.bounded {a p : R} {x : ℤ → R} (h : Leading a x p)
    (hz : ∀ n ≤ 0, x n = 0) : WeakBound (difference a x) := by
  intro μ
  obtain ⟨A,hA⟩ := bound_difference a h μ
  refine ⟨A,fun n => ?_⟩
  rcases lt_or_ge n 0 with hn | hn
  · rw [difference_causal a hz n hn,map_zero,abs_zero]
    exact (abs_nonneg _).trans (hA 0)
  rw [← Int.toNat_of_nonneg hn]
  specialize hA n.toNat
  dsimp only at hA
  rw [Nat.cast_add,Nat.cast_one,pow_succ',mul_assoc,mul_sub,sub_sub_sub_cancel_right] at hA
  exact hA

end

namespace Loop

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (l : Loop ι κ) (F : ι → MvPowerSeries ι ℝ) (M : ℕ) (a : (ι → ℝ) → ℝ)
local notation "J" => Separated.Quotient F M
local notation "V" => (κ → ℝ)
local notation "Z" => (ι → ℝ)

/-- The template readings `w` begin in degree one. The external reading
`v` begins in degree zero. Their leading terms are `p` and `q`. -/
structure Expansion (w : ℤ → κ → J) (p : κ → J) (v : ℤ → J) (q : J) : Prop where
  initial : ∀ n ≤ 0, w n = 0
  solve : Grid.block F M l.gram ∘ w = Grid.rows F M l.source +
    history (fun j => Grid.block F M (l.step j)) w
  observe : v = Grid.scalar F M l.direct + history (fun j => Grid.form F M (l.edge j)) w
  vector : ∀ i, Leading (sample F M a) (fun n => w n i) (p i)
  scalar : Leading (sample F M a) v q

namespace Expansion

variable {l F M a} {w : ℤ → κ → Separated.Quotient F M} {p : κ → Separated.Quotient F M}
    {v : ℤ → Separated.Quotient F M} {q : Separated.Quotient F M}
    (h : l.Expansion F M a w p v q)
local notation "b" => sample F M a

include h

theorem lift :
    ∃ x : Z → Line V, AnalyticAt ℝ x 0 ∧
      Grid.rows F M x = difference b w ∧ ∀ n < 0, ∀ z, x z n = 0 := by
  have hb (i : κ) : WeakBound (fun n => difference b w n i) := (h.vector i).bounded
    (fun n hn => congrFun (h.initial n hn) i)
  obtain ⟨x,hx,he,hz⟩ := Grid.lift F M hb
  exact ⟨x,hx,he,fun n hn => hz n (difference_causal b h.initial n hn)⟩

theorem shift :
    Grid.block F M l.gram ∘ difference b w -
      history (fun j => Grid.block F M (l.step j)) (difference b w) =
      difference b (Grid.rows F M l.source) := by
  funext n
  rw [Pi.sub_apply,Function.comp_apply,← difference_map,← difference_history b _ (h.initial 0 le_rfl),
    h.solve,difference_add,add_sub_cancel_right]

theorem edge :
    difference b v = difference b (Grid.scalar F M l.direct) +
      history (fun j => Grid.form F M (l.edge j)) (difference b w) := by
  funext n
  rw [h.observe,difference_add,difference_history b _ (h.initial 0 le_rfl)]
  rfl

theorem transfer (hr : l.Regular) (ha : AnalyticAt ℝ a 0)
    {x : Z → Line V} (hx : AnalyticAt ℝ x 0) (he : Grid.rows F M x = difference b w)
    (hz : ∀ n < 0, ∀ z, x z n = 0) :
    Grid.rows F M (fun z => l.operator z (x z)) =
      Grid.rows F M (fun z => delta (a z) (l.source z)) := by
  have hc : AnalyticAt ℝ (fun z => Line.move 0 (l.gram z)) 0 :=
    ((Line.move (E := V) (F := V) 0).analyticAt _).comp hr.gram
  simp only [operator,_root_.sub_apply]
  rw [Grid.rows_sub F M (analytic_apply hc hx) (analytic_apply hr.memory hx),
    Grid.rows_constant F M hr.gram hx,Grid.rows_history F M hr.past hr.step hx hz,
    he,Grid.rows_delta F M ha hr.source]
  exact h.shift

end Expansion
end Loop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
