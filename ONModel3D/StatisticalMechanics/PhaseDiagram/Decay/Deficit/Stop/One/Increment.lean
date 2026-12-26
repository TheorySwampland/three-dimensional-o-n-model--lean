module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Last

/-! Projected increments from pre-step bounds only, including a possible overrun of the
common stop by its last step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}


theorem add_sq {E : Type} [SeminormedAddCommGroup E] (x y : E) :
    ‖x+y‖ ^ 2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

theorem sub_sq {E : Type} [SeminormedAddCommGroup E] (x y : E) :
    ‖x-y‖ ^ 2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  simpa only [sub_eq_add_neg,norm_neg] using add_sq x (-y)

namespace Column

variable (B : Column S V) (P : Panel B.site m J Λ ι) (w : Cell J K V → ℝ)
  (ξ : Record K) {e : ι → ℝ}
  (he : ∀ i, 0 ≤ e i)
  (hp : ∀ i, ∀ k, P.lo i ≤ k → k ≤ P.hi i → k < S.time ξ →
    ‖P.project i (B.path w k ξ)‖^2 ≤ e i)
include he hp

omit [Fintype ι] in
theorem segment_change (t : Fin K) (ht : S.time ξ = t.val + 1) (i : ι) :
    ‖P.project i (B.path w (P.hi i) ξ - B.path w (P.lo i) ξ)‖ ^ 2 ≤
      8 * e i + 2 * (if P.lo i ≤ t.val ∧ t.val < P.hi i then
        ‖P.project i (B.noise w t ξ + B.trail w t ξ)‖ ^ 2 else 0) := by
  have hl := (P.bounds i).1
  by_cases hi : P.lo i ≤ t.val
  · have h₁ := hp i _ le_rfl hl (by omega)
    by_cases hj : t.val < P.hi i
    · have h₂ := hp i _ hi hj.le (by omega)
      rw [ite_eq_left ⟨hi,hj⟩,B.later w ξ (show S.time ξ ≤ P.hi i by omega),ht,
        B.last_step,add_sub_right_comm,map_add,map_sub]
      refine (add_sq _ _).trans (add_le_add ?_ le_rfl)
      linarith only [sub_sq (P.project i (B.path w t.val ξ))
        (P.project i (B.path w (P.lo i) ξ)),h₁,h₂]
    · have h₂ := hp i _ hl le_rfl (by omega)
      rw [ite_eq_right fun h => hj h.2,map_sub]
      linarith only [sub_sq (P.project i (B.path w (P.hi i) ξ))
        (P.project i (B.path w (P.lo i) ξ)),h₁,h₂,he i]
  · rw [ite_eq_right fun h => hi h.1,B.later w ξ (show S.time ξ ≤ P.hi i by omega),
      B.later w ξ (show S.time ξ ≤ P.lo i by omega),sub_self,map_zero,norm_zero]
    have := he i
    norm_num
    linarith

theorem projected {a d : ℝ} (ha : 0 ≤ a)
    (hn : ∀ k : Fin K, k.val+1 = S.time ξ → ‖B.noise w k ξ‖ ^ 2 ≤ a)
    (hD : ∀ k ≤ K, ‖Report.partialSum (B.trail w) k ξ‖ ≤ d) :
    (∑ i, ‖P.project i (B.path w (P.hi i) ξ - B.path w (P.lo i) ξ)‖ ^ 2) ≤
      8 * ∑ i, e i + 4*a + 16*d^2 := by
  cases ht : S.time ξ with
  | zero =>
    have hl (i : ℕ) := B.later w ξ (show S.time ξ ≤ i by omega)
    rw [sum_eq_zero (fun i _ => by rw [hl (P.hi i),hl (P.lo i),sub_self,map_zero,norm_zero,
      zero_pow two_ne_zero])]
    have := sum_nonneg (s := univ) fun i _ => he i
    positivity
  | succ k =>
    let t : Fin K := ⟨k,by have := S.le ξ; omega⟩
    have ht' : S.time ξ = t.val + 1 := ht
    refine (sum_le_sum fun i _ => B.segment_change P w ξ he hp t ht' i).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have h₁ := (P.active t.val (B.noise w t ξ + B.trail w t ξ)).trans (add_sq _ _)
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (B.last_drift w t ξ hD) 2
    linarith only [h₁,h₂,hn t ht'.symm]

end Column

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
