module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Law
import Mathlib.Tactic

/-! The first step of a path in the squared radii, and the paths of a graph without the
bonds of an observed set. A word of that graph spends no time in the set, so its kernel is
at most the restriction of the full one, plateau/hit.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (finish finish_cons tsum_list)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Graph.Bridge (graph)
open XY

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {F : Reading I} {q : I → ℝ}
  {a b c : I}

/-- The words from `a` to `b` start with `a`. -/
theorem act_bare (g : Bridge.Graph I E) (F : Reading I) (a b : I) (q : I → ℝ) :
    act (bare g a b) F q =
      ∑' w, (if finish a w = b then rate g a w else 0) * integrate (a :: w) F q := by
  rw [act, tsum_list, bare, zero_mul, zero_add, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · exact tsum_congr fun w => by simp [bare]
  · intro i _ hi
    simp [bare, hi]

/-- The first step of a path. -/
theorem act_step (g : Bridge.Graph I E) (hF : Measurable F) (a b : I) (q : I → ℝ) :
    act (bare g a b) F q = primitive a (fun r => (if a = b then F r else 0) +
      ∑ c, ENNReal.ofReal (g.jump a c) * act (bare g c b) F r) q := by
  rw [act_bare]
  have hm (w : List I) : Measurable fun t => integrate w F (Function.update q a t) :=
    (measurable_integrate w hF).comp (measurable_change a q)
  have h1 (w : List I) : (if finish a w = b then rate g a w else 0) * integrate (a :: w) F q =
      ∫⁻ t in Ioo 0 (q a), (if finish a w = b then rate g a w else 0) *
        integrate w F (Function.update q a t) := by
    rw [lintegral_const_mul _ (hm w)]
    rfl
  simp only [h1]
  rw [← lintegral_tsum fun w => ((hm w).const_mul _).aemeasurable, primitive]
  refine lintegral_congr fun t => ?_
  rw [tsum_list]
  congr 1
  · by_cases hab : a = b
    · rw [ite_eq_left (show finish a [] = b from hab), ite_eq_left hab, rate, one_mul]
      rfl
    · rw [ite_eq_right (show ¬finish a [] = b from hab), ite_eq_right hab, zero_mul]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [act_bare, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    rw [finish_cons, rate]
    split_ifs
    · rw [mul_assoc]
    · simp

variable (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (S : Finset I)

/-- The couplings without the bonds of a set. -/
def cut (u v : E → I) (J : E → ℝ) (S : Finset I) (e : E) : ℝ := if u e ∈ S ∨ v e ∈ S then 0 else J e

omit [Fintype I] [Fintype E] in
theorem cut_nonneg (hJ : ∀ e, 0 ≤ J e) (S : Finset I) (e : E) : 0 ≤ cut u v J S e :=
  ite_nonneg le_rfl (hJ e)

omit [Fintype I] in
theorem jump_cut (a b : I) : (graph u v (cut u v J S) (cut_nonneg u v hJ S)).jump a b =
    if a ∈ S ∨ b ∈ S then 0 else (graph u v J hJ).jump a b := by
  have h (d : Current.Arrow E) : (if (graph u v (cut u v J S) (cut_nonneg u v hJ S)).tail d = a ∧
      (graph u v (cut u v J S) (cut_nonneg u v hJ S)).head d = b then
        Current.rate (cut u v J S) d else 0) = if a ∈ S ∨ b ∈ S then 0 else
          if (graph u v J hJ).tail d = a ∧ (graph u v J hJ).head d = b then Current.rate J d else 0 := by
    rcases d with ⟨e, s⟩
    cases s <;> simp only [Bridge.Graph.tail, Bridge.Graph.head, graph, Current.rate, cut,
      Bool.false_eq_true, ite_false, ite_true] <;> split_ifs <;> simp_all
  rw [Bridge.Graph.jump, Bridge.Graph.jump]
  refine (Finset.sum_congr rfl fun d _ => h d).trans ?_
  split_ifs
  · exact Finset.sum_const_zero
  · rfl

theorem rate_cut_le (w : List I) (a : I) :
    rate (graph u v (cut u v J S) (cut_nonneg u v hJ S)) a w ≤
      if ∀ c ∈ w, c ∉ S then rate (graph u v J hJ) a w else 0 := by
  induction w generalizing a with
  | nil => simp [rate]
  | cons c w ih =>
    rw [rate, rate, jump_cut]
    have h1 := ih c
    by_cases hc : a ∈ S ∨ c ∈ S
    · rw [ite_eq_left hc, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
    · rw [ite_eq_right hc]
      by_cases hw : ∀ c ∈ w, c ∉ S
      · rw [ite_eq_left hw] at h1
        rw [ite_eq_left (by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact fun h => hc (.inr h)
          · exact hw d hd)]
        exact mul_le_mul_right h1 _
      · rw [ite_eq_right hw] at h1
        rw [nonpos_iff_eq_zero.mp h1, mul_zero]
        exact zero_le

omit [Fintype I] in
/-- A word outside a set reads only the radii which agree with the old ones on this set. -/
theorem integrate_congr {G : Reading I} {w : List I} (hw : ∀ c ∈ w, c ∉ S) {q₀ : I → ℝ}
    (h : ∀ r, (∀ x, 0 < r x) → (∀ x, r x ≤ q₀ x) → (∀ s ∈ S, r s = q₀ s) → F r = G r)
    {q : I → ℝ} (hq : ∀ x, 0 < q x) (hQ : ∀ x, q x ≤ q₀ x) (hS : ∀ s ∈ S, q s = q₀ s) :
    integrate w F q = integrate w G q := by
  induction w generalizing q with
  | nil => exact h q hq hQ hS
  | cons a w ih =>
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ha : a ∉ S := hw a (List.mem_cons_self ..)
    refine ih (fun c hc => hw c (List.mem_cons_of_mem _ hc)) (fun x => ?_) (fun x => ?_) fun s hs => ?_
    · by_cases hx : x = a
      · subst hx; simpa using ht.1
      · simpa [Function.update_of_ne hx] using hq x
    · by_cases hx : x = a
      · subst hx; simpa using ht.2.le.trans (hQ x)
      · simpa [Function.update_of_ne hx] using hQ x
    · rw [Function.update_of_ne (fun he => ha (by rw [← he]; exact hs)), hS s hs]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
