module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Cut

/-! Prefix comparisons with a terminal charge. At a continuing
arrival the previous selection is carried forward. On exit the
uncovered part of its remaining time goes into the stopped integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix

open MeasureTheory NonGaussian NonGaussian.Bridge Scaling.Thermal.Length.Weak
open scoped ENNReal Classical

variable {I E D : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (T : Finset D) (P : D → I) (B : Plan I)

def due (Φ : List I → (I → ℝ) → ℝ≥0∞) : Process I :=
  fun u => Stop.flow G T P (Φ u)

theorem due_adapted {Φ : List I → (I → ℝ) → ℝ≥0∞}
    (hΦ : ∀ u, Measurable (Φ u)) : adapted (due G T P Φ) :=
  fun u _ => Stop.measurable_flow G T P (hΦ u) _

variable {F : (I → ℝ) → ℝ≥0∞} {H : Process I} {Φ : List I → (I → ℝ) → ℝ≥0∞}

theorem settle (hf : Measurable F) (hh : adapted H) (hΦ : ∀ u, Measurable (Φ u))
    (u : List I) (y : I) (r : I → ℝ)
    (h : ∀ t ∈ Set.Ioo 0 (r y),
      let s := Function.update r y t
      Φ (u ++ [y]) s ≤ F s ∧ ∀ j,
        Stop.flow G T P (Φ (u ++ [y])) j s ≤ Stop.flow G T P F j s + H (u ++ [y]) j s) :
    Stop.flow G T P (Φ (u ++ [y])) y r + advance G (B.before (payment G T P F)) u y r ≤
      advance G (B.after H) u y r + Stop.flow G T P F y r +
        advance G (B.before (due G T P Φ)) u y r := by
  have ha := B.after_adapted hh
  have hc := B.before_adapted (payment_adapted G T P hf)
  have hd := B.before_adapted (due_adapted G T P hΦ)
  apply (ENNReal.mul_le_mul_iff_left (Stop.Z_pos G r).ne' (Stop.Z_finite G r)).mp
  simp only [add_mul,advance]
  rw [Stop.nextStep_eq G y r (hc _),Stop.nextStep_eq G y r (ha _),
    Stop.nextStep_eq G y r (hd _),Stop.recursion G T P y r (hΦ _),
    Stop.recursion G T P y r hf]
  have hm := Stop.measurable_move G y (ha (u ++ [y]))
  have hn := Stop.measurable_step G T P y hf
  rw [← Stop.stay_add G y r (Stop.measurable_step G T P y (hΦ _)),
    ← Stop.stay_add G y r hm,← Stop.stay_add G y r (show Measurable (fun s =>
      Stop.move G y (B.after H (u ++ [y])) s + Stop.step G T P y F s) from hm.add hn)]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  refine mul_le_mul_left ?_ _
  let s := Function.update r y t
  obtain ⟨h₁,h₂⟩ := h t ht
  have h₃ : Stop.finishAt T P y (Φ (u ++ [y])) s ≤ Stop.finishAt T P y F s := by
    refine Finset.sum_le_sum fun _ _ => ?_
    split
    · exact h₁
    exact le_rfl
  have h₄ :
      Stop.move G y (Stop.flow G T P (Φ (u ++ [y]))) s +
      Stop.move G y (B.before (payment G T P F) (u ++ [y])) s ≤
      Stop.move G y (B.after H (u ++ [y])) s + Stop.move G y (Stop.flow G T P F) s +
      Stop.move G y (B.before (due G T P Φ) (u ++ [y])) s := by
    simp only [Stop.move,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [← mul_add]
    refine mul_le_mul_right ?_ _
    by_cases he : B.live (u ++ [y]) s
    · simp only [Plan.before,Plan.after,he,ite_true,zero_add,due,payment,add_comm,le_refl]
    simp only [Plan.before,Plan.after,he,ite_false,add_zero]
    exact (h₂ j).trans_eq (add_comm ..)
  unfold Stop.step
  dsimp only
  rw [add_assoc]
  exact (add_le_add h₃ h₄).trans_eq (by ac_rfl)

variable {q : I → ℝ} {D₀ : Process I}

theorem transfer_step (hf : Measurable F) (hh : adapted H) (hΦ : ∀ u, Measurable (Φ u))
    (hD : ∀ u y r, 0 ≤ r → r ≤ q → B.test r ≤ B.limit →
      D₀ u y r + Stop.flow G T P (Φ u) y r ≤ Stop.flow G T P (Φ (u ++ [y])) y r)
    (h : ∀ u y r, 0 ≤ r → r ≤ q → B.test r ≤ B.limit →
      ∀ t ∈ Set.Ioo 0 (r y), let s := Function.update r y t
      Φ (u ++ [y]) s ≤ F s ∧ ∀ j,
        Stop.flow G T P (Φ (u ++ [y])) j s ≤ Stop.flow G T P F j s + H (u ++ [y]) j s)
    (u : List I) (y : I) (r : I → ℝ) (hr : 0 ≤ r) (he : r ≤ q) :
    B.before D₀ u y r + B.before (due G T P Φ) u y r +
      advance G (B.before (payment G T P F)) u y r ≤
      exit G B H u y r + B.before (payment G T P F) u y r +
      advance G (B.before (due G T P Φ)) u y r := by
  by_cases h₀ : B.live u r
  · simp only [exit,Plan.before,ite_eq_left h₀]
    exact (add_le_add (hD u y r hr he h₀.2) le_rfl).trans
      (settle G T P B hf hh hΦ u y r (h u y r hr he h₀.2))
  have hm := payment_adapted G T P hf
  have hz := exit_identity G B hm u y hr
  have hi : B.before (advance G (payment G T P F)) u y r = 0 := ite_eq_right h₀
  rw [hi] at hz
  have ht : advance G (B.before (payment G T P F)) u y r = 0 :=
    le_antisymm (le_add_self.trans_eq hz) zero_le
  rw [ht,Plan.before,ite_eq_right h₀,Plan.before,ite_eq_right h₀,zero_add,zero_add]
  exact zero_le

def quota (N : ℕ) (C : ℝ≥0∞) : Process I :=
  fun u y r => ((N-u.length:ℕ):ℝ≥0∞) * C * Stop.flow G T P 1 y r

theorem quota_next (N : ℕ) (C : ℝ≥0∞) (u : List I) (y : I) (r : I → ℝ) :
    advance G (quota G T P N C) u y r ≤
      ((N-(u.length+1):ℕ):ℝ≥0∞) * C * Stop.flow G T P 1 y r := by
  have hm := payment_adapted G T P (F := 1) measurable_const
  have ht := advance_scale G (((N-(u.length+1):ℕ):ℝ≥0∞) * C) hm
  have he := congrFun (congrFun (congrFun ht u) y) r
  simp only [advance,payment] at he
  unfold advance quota
  simp only [List.length_append,List.length_singleton]
  rw [he]
  exact mul_le_mul_right (advance_payment G T P (F := 1) measurable_const u y r) _

theorem visit_finite (a : I) (hq : 0 ≤ q) (hh : adapted H) {C : ℝ≥0∞} (hc : C ≠ ⊤)
    (h : ∀ u y r, 0 ≤ r → r ≤ q → H u y r ≤ C * Stop.flow G T P 1 y r) :
    visit G a q (B.before H) ≠ ⊤ := by
  have hm : adapted (quota G T P B.depth C) :=
    fun _ _ => (Stop.measurable_flow G T P (F := 1) measurable_const _).const_mul _
  have hf : quota G T P B.depth C [] a q ≠ ⊤ := by
    rw [quota,Stop.flow_one G T P hq]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc)
      ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hf (Stop.telescope G a hq _ _ (B.before_adapted hh) hm ?_)
  intro u y r hr he
  refine (add_le_add le_rfl (quota_next G T P B.depth C u y r)).trans ?_
  rw [quota,Plan.before]
  split
  · next hl =>
    have hs := hl.1
    rw [show B.depth - u.length = B.depth - (u.length+1) + 1 by omega,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,add_comm]
    exact add_le_add le_rfl (h u y r hr he)
  rw [zero_add]
  exact mul_le_mul_left (mul_le_mul_left (Nat.cast_le.mpr (by omega)) _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix
end
