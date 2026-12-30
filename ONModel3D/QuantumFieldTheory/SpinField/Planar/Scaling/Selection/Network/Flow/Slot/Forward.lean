module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Comparison

/-! Extend the forward renewal by zero at all negative indices. No estimate for negative powers of the leading multiplier is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ

section
variable {R E G : Type} [Ring R] [AddCommGroup E] [Module R E]
    [AddCommGroup G] [Module R G]

def extend (x : ℕ → E) (n : ℤ) : E := if n < 0 then 0 else x n.toNat

theorem extend_negative (x : ℕ → E) {n : ℤ} (hn : n < 0) : extend x n = 0 :=
  ite_eq_left hn

theorem extend_nat (x : ℕ → E) (n : ℕ) : extend x n = x n := by
  rw [extend,ite_eq_right (by omega),Int.toNat_natCast]

theorem extend_nonpos {x : ℕ → E} (hx : x 0 = 0) {n : ℤ} (hn : n ≤ 0) : extend x n = 0 := by
  rw [extend,Int.toNat_eq_zero.mpr hn,hx,ite_self]

theorem history_succ (A : ℕ → E →ₗ[R] G) {x : ℕ → E} (hx : x 0 = 0) (n : ℕ) :
    history A (extend x) (n+1 : ℕ) = ∑ j ∈ Finset.range n, A j (x (n-j)) := by
  rw [history,Int.toNat_natCast,Finset.sum_range_succ,Nat.cast_succ,sub_self,
    extend_nonpos hx le_rfl,map_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show (n:ℤ)+1-((j:ℤ)+1) = (↑(n-j) : ℤ) by omega,extend_nat]

end

namespace Loop

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (l : Loop ι κ) (F : ι → MvPowerSeries ι ℝ) (M : ℕ) (a : (ι → ℝ) → ℝ)
local notation "J" => Separated.Quotient F M
local notation "b" => sample F M a

/-- Forward equations on the coefficients of two pairings. The left-hand
pairing has a fixed finite number of rows, one for each outer template. -/
structure Forward (w : ℕ → κ → J) (p : κ → J) (v : ℕ → J) (q : J) : Prop where
  initial : w 0 = 0
  base : v 0 = Grid.scalar F M l.direct 0
  solve : ∀ n : ℕ, Grid.block F M l.gram (w (n+1)) = Grid.rows F M l.source (n+1 : ℕ) +
    ∑ j ∈ Finset.range n, Grid.block F M (l.step j) (w (n-j))
  observe : ∀ n : ℕ, v (n+1) = Grid.scalar F M l.direct (n+1 : ℕ) +
    ∑ j ∈ Finset.range n, Grid.form F M (l.edge j) (w (n-j))
  vector : ∀ i, WeakBound fun n : ℕ => w n i - b^n * p i
  scalar : WeakBound fun n : ℕ => v n - b^n * q

namespace Forward

variable {l F M a} {w : ℕ → κ → Separated.Quotient F M} {p : κ → Separated.Quotient F M}
    {v : ℕ → Separated.Quotient F M} {q : Separated.Quotient F M}
    (h : l.Forward F M a w p v q) (hy : ∀ n ≤ 0, Grid.rows F M l.source n = 0)
    (ht : ∀ n < 0, Grid.scalar F M l.direct n = 0)

include h hy ht

theorem expansion : l.Expansion F M a (extend w) p (extend v) q := by
  refine ⟨fun _ hn => extend_nonpos h.initial hn,?_,?_,?_,?_⟩
  · funext n
    rw [Function.comp_apply,Pi.add_apply]
    rcases le_or_gt n 0 with hn | hn
    · rw [extend_nonpos h.initial hn,map_zero,hy n hn,history_nonpos _ _ hn,add_zero]
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = ((k+1 : ℕ):ℤ) := ⟨n.toNat - 1,by omega⟩
    rw [hk,history_succ _ h.initial,extend_nat,h.solve]
  · funext n
    rw [Pi.add_apply]
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [extend_negative _ hn,ht n hn,history_nonpos _ _ hn.le,add_zero]
    · rw [hn,history_nonpos _ _ le_rfl,add_zero]
      exact (extend_nat v 0).trans h.base
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = ((k+1 : ℕ):ℤ) := ⟨n.toNat - 1,by omega⟩
    rw [hk,history_succ _ h.initial,extend_nat,h.observe]
  · intro i
    simpa only [Leading,extend_nat] using h.vector i
  · simpa only [Leading,extend_nat] using h.scalar

theorem split (hr : l.Regular) (ha : AnalyticAt ℝ a 0) (hg : 1 < a 0) (n : ℕ) :
    v n = b^n * q + Grid.scalar F M l.solution n := by
  simpa only [extend_nat] using (h.expansion hy ht).split hr ha hg n

end Forward
end Loop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
