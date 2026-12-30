module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Vote
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Complete the delayed descent. Whenever the delay
is exhausted, an empty intermediate range allows a restart at the
same node. The cutoff depends only on the finite pool of tasks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree

open Finset
open Sweep (State Status Witness exposed)
open scoped Classical

variable {T E : Type} [MetricSpace E] {B : Balls T E} {G : Grid E}
    {p : T → Prop} {s : State T} {a b i : T} {z y x : E} {r d R : ℝ}
    {m j n : ℕ}

open Filter
open scoped Topology

variable [Fintype T]

private theorem build (G : Grid E) (hm : 0 < m) (hp : Marked s p) (n : ℕ) :
    ∀ z r, 0 < r → (∀ i, shrink r n < B.radius i) → Span B p z r →
      ∀ j, Ready B p s z r j → Win G B s m n z r ∨ Delay B s m j z r := by
  induction n with
  | zero =>
    intro z r hr hf h j hj
    obtain ⟨i,hi⟩ := h.mark hr hj
    have hx : r < B.radius i := by simpa [shrink] using hf i
    exact (hx.not_ge (hi.trans (div_le_self hr.le (by norm_num)))).elim
  | succ n ih =>
    intro z r hr hf h
    have step (j : ℕ) (hs : Ready B p s z r (j+1)) :
        Win G B s m (n+1) z r ∨ Delay B s m (j+1) z r := by
      refine advance h hr hp hs fun x _ hx hx' => ih x _ (by positivity) ?_ hx j hx'
      exact fun i => by rw [← shrink_succ]; exact hf i
    intro j hj
    cases j with
    | succ j => exact step j hj
    | zero =>
      by_cases hv : Delay B s m 0 z r
      · exact Or.inr hv
      have hh := hj.restart (m := m) hr (lt_of_not_ge hv)
      have hs : ∀ k, 0 < k → Ready B p s z r k →
          Win G B s m (n+1) z r ∨ Delay B s m k z r := by
        intro k hk
        cases k with
        | zero => exact (lt_irrefl _ hk).elim
        | succ k => exact step k
      exact Or.inl ((hs m hm hh).elim id fun h' => h'.group)

theorem Span.win (h : Span B p z r) (hr : 0 < r)
    (hp : Marked s p) (hm : 0 < m) (hf : ∀ i, shrink r (n+1) < B.radius i)
    (hs : ∀ i, p i → B.radius i ≤ shrink r (m+1)) (G : Grid E) :
    Win G B s m (n+1) z r := by
  have hj : Ready B p s z r m := by
    refine ⟨fun i hi _ => (hs i hi).trans ?_,fun i hi _ _ => hs i hi⟩
    rw [shrink_succ]
    exact shrink_le (by positivity) _
  exact (build G hm hp (n+1) z r hr hf h m hj).elim id fun h' => h'.group

omit [MetricSpace E] in
theorem cutoff (B : Balls T E) (r : ℝ) :
    ∃ n, ∀ i, shrink r (n+1) < B.radius i := by
  have ht : Tendsto (fun n : ℕ => shrink r (n+1)) atTop (𝓝 0) := by
    have hv := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 256⁻¹ by norm_num) (by norm_num)
    simp only [shrink_succ]
    simpa only [shrink,div_eq_mul_inv,inv_pow,mul_zero] using
      (tendsto_const_nhds (x := r/256)).mul hv
  exact (eventually_all.mpr fun i => ht.eventually (gt_mem_nhds (B.positive i))).exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree
end
