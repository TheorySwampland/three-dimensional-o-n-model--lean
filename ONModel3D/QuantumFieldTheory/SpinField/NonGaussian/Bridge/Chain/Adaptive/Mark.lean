module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Swap

/-! A path spends absolute time at most one at each site. The mark at a
site of the chosen set is therefore at most the unmarked continuation, and
the time on the set is at most its volume with the same continuation.
Without a set the continuation is the first time moment of the whole path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge
open scoped ENNReal

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {α φ τ : I → ℝ≥0∞} {P : Reading I} {A : (I → ℝ) → I → Finset I} {c : ℝ≥0∞}
  {G : I → Reading I} {q r : I → ℝ} {F : Reading I}

omit [Fintype I] in
private theorem word_reverse (a b : I) (w : List I) : bare g b a w.reverse = bare g a b w := by
  cases w with
  | nil => simp [bare]
  | cons i w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨v,j,rfl⟩
    · by_cases ha : i = a <;> by_cases hb : i = b <;> simp [bare,rate,ha,hb]
    · rw [List.concat_eq_append,List.reverse_cons,List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.cons_append,bare,bare,Signed.rate_reverse g i j v,
        finish_append,finish_append]
      exact if_congr (and_comm) rfl rfl

omit [Fintype I] in
private theorem act_reverse (a b : I) (hF : Measurable F) :
    act (bare g a b) F = act (bare g b a) F := by
  funext r
  rw [act,act,← (List.reverse_involutive.toPerm _).tsum_eq]
  refine tsum_congr fun w => ?_
  change bare g a b w.reverse * integrate w.reverse F r = _
  rw [word_reverse,Signed.integrate_reverse w hF]

/-- Without a chosen set the continuation to the terminal is the first time
moment of the whole path in the window of the mark. -/
theorem first_ending (hq : 0 ≤ q) (hQ : q ≤ 1) (α φ τ : I → ℝ≥0∞) :
    first g α φ (ending g τ) q = Z g q * ∑ a, α a * ∑ x, φ x *
      ∑ b, τ b * ENNReal.ofReal (pairResponse g q a b x / 2) := by
  have hm (y b : I) : Measurable (act (bare g y b) (Z g)) := measurable_act _ (measurable_Z g)
  have hs (a x : I) : act (bare g a x) (fun r => ∑ b, τ b * act (bare g x b) (Z g) r) q =
      ∑ b, act (bare g a x) (fun r => τ b * act (bare g x b) (Z g) r) q :=
    Marks.act_sum _ _ (fun b _ => (hm x b).const_mul _) q
  have key (a x b : I) : act (bare g a x) (fun r => τ b * act (bare g x b) (Z g) r) q =
      τ b * (Z g q * ENNReal.ofReal (pairResponse g q a b x / 2)) := by
    rw [act_scale _ (hm x b),act_reverse g a x (hm x b),Signed.two_legs g a b x (measurable_Z g),
      time_simple g a b x hq hQ]
  unfold first ending
  simp only [hs,key,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun b _ => by ring

/-- A path through `y` read at its time there is at most the unmarked path. -/
theorem mark_le (x y b : I) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    act (bare g x y) (act (bare g y b) (Z g)) r ≤ act (bare g x b) (Z g) r := by
  rw [act_reverse g x y (measurable_act _ (measurable_Z g)),
    Signed.two_legs g x b y (measurable_Z g)]
  refine Marks.below _ h0 fun s hs _ => ?_
  refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr ?_)
  have h2 : r y ≤ 1 := h1 y
  have h3 : 0 ≤ s y := hs y
  linarith only [h3,h2]

theorem after_le (h0 : 0 ≤ r) (h1 : r ≤ 1) (x : I) :
    after g A c (ending g τ) x r ≤ c * ((A r x).card * ending g τ x r) := by
  have hm (y b : I) : Measurable (act (bare g y b) (Z g)) := measurable_act _ (measurable_Z g)
  unfold after ending
  calc ∑ y ∈ A r x, c * act (bare g x y) (fun r' => ∑ b, τ b * act (bare g y b) (Z g) r') r
      = ∑ y ∈ A r x, c * ∑ b, τ b * act (bare g x y) (act (bare g y b) (Z g)) r := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Marks.act_sum _ _ (fun b _ => (hm y b).const_mul _)]
        exact congrArg _ (Finset.sum_congr rfl fun b _ => act_scale _ (hm y b) _ _)
    _ ≤ ∑ y ∈ A r x, c * ∑ b, τ b * act (bare g x b) (Z g) r := by
        gcongr with y _ b _
        exact mark_le g x y b h0 h1
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

theorem first_scale (hG : ∀ x, Measurable (G x)) (c : ℝ≥0∞) :
    first g α φ (fun x r => c * G x r) q = c * first g α φ G q := by
  unfold first
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [act_scale _ (hG x)]
  ring

theorem measurable_card (hA : ∀ x y, MeasurableSet {r | y ∈ A r x}) (x : I) :
    Measurable fun r => ((A r x).card : ℝ≥0∞) := by
  have he : (fun r => ((A r x).card : ℝ≥0∞)) = fun r => ∑ y, if y ∈ A r x then 1 else 0 := by
    funext r
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [he]
  exact Finset.measurable_sum _ fun y _ => Measurable.ite (hA x y) measurable_const measurable_const

theorem measurable_ending (τ : I → ℝ≥0∞) (y : I) : Measurable (ending g τ y) :=
  Finset.measurable_sum _ fun _ _ => (measurable_act _ (measurable_Z g)).const_mul _

/-- The time on the chosen set is at most its volume in units `1/c`. -/
theorem marked_le (hq : 0 ≤ q) (hQ : q ≤ 1) (hP : Measurable P)
    (hA : ∀ x y, MeasurableSet {r | y ∈ A r x}) :
    marked g α φ P A c τ q ≤
      c * first g α φ (fun x r => P r * ((A r x).card * ending g τ x r)) q := by
  calc marked g α φ P A c τ q
      ≤ first g α φ (fun x r => c * (P r * ((A r x).card * ending g τ x r))) q := by
        refine first_mono g hq fun x r h0 hr => ?_
        calc P r * after g A c (ending g τ) x r ≤ P r * (c * ((A r x).card * ending g τ x r)) :=
              mul_le_mul' le_rfl (after_le g h0 (hr.trans hQ) x)
          _ = _ := by ring
    _ = _ := first_scale g (G := fun x r => P r * ((A r x).card * ending g τ x r))
        (fun x => hP.mul ((measurable_card hA x).mul (measurable_ending g τ x))) c

theorem marked_volume (hq : 0 ≤ q) (hQ : q ≤ 1) (hA : ∀ x y, MeasurableSet {r | y ∈ A r x}) :
    marked g α φ (fun _ => 1) A c τ q ≤ c * volume g α φ A τ q := by
  have h := marked_le g (α := α) (φ := φ) (c := c) (τ := τ) hq hQ (P := fun _ => 1)
    measurable_const hA
  simp only [one_mul] at h
  exact h


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
