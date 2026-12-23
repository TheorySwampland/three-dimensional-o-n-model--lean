module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph

/-! The two legs of a double mark at x are the two halves of one path marked by its absolute time at x. Reverse the first half and count every visit to x. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed

open MeasureTheory
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Graph I E)
  {q r : I → ℝ} {f h : I → ℝ} {F : Reading I} {a b x : I}

omit [Fintype I] in
theorem integrate_append (u v : List I) (F : Reading I) :
    integrate (u ++ v) F = integrate u (integrate v F) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,integrate,integrate,ih]

omit [Fintype I] in
theorem integrate_reverse (u : List I) (hF : Measurable F) :
    integrate u.reverse F = integrate u F := by
  induction u generalizing F with
  | nil => rfl
  | cons a u ih =>
    rw [List.reverse_cons,integrate_append,ih (measurable_integrate [a] hF)]
    exact integrate_primitive u a hF

/-- Every visit to x cuts the word once. -/
theorem tsum_cut (x : I) (h : List I → ℝ≥0∞) :
    (∑' s, ∑' t, h (s ++ x :: t)) = ∑' w : List I, (w.count x : ℝ≥0∞) * h w := by
  have hc (w : List I) :
      (∑' s : List I, ∑' t : List I, if s ++ x :: t = w then (1:ℝ≥0∞) else 0) = w.count x := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [tsum_list]
      have hs (j : I) : (∑' s : List I, ∑' t : List I,
          if j :: s ++ x :: t = i :: w then (1:ℝ≥0∞) else 0) =
            if j = i then (w.count x : ℝ≥0∞) else 0 := by
        by_cases hj : j = i
        · simp only [hj,List.cons_append,List.cons.injEq,true_and,ite_true,ih]
        · simp [hj]
      simp only [hs,Finset.sum_ite_eq',Finset.mem_univ,ite_true,List.nil_append,List.cons.injEq]
      by_cases hi : x = i
      · subst i
        simp [add_comm]
      · simp [hi,List.count_cons_of_ne (Ne.symm hi)]
  have he (s t : List I) : h (s ++ x :: t) =
      ∑' w : List I, (if s ++ x :: t = w then 1 else 0) * h w := by
    rw [tsum_eq_single (s ++ x :: t) fun w hw => by rw [ite_eq_right (Ne.symm hw),zero_mul],
      ite_eq_left rfl,one_mul]
  simp only [he]
  simp only [fun s : List I => tsum_comm (f := fun t w : List I =>
    (if s ++ x :: t = w then (1:ℝ≥0∞) else 0) * h w)]
  rw [tsum_comm]
  exact tsum_congr fun w => by simp only [ENNReal.tsum_mul_right,hc]

omit [Fintype I] in
theorem rate_append (i : I) (s t : List I) :
    rate g i (s ++ t) = rate g i s * rate g (finish i s) t := by
  induction s generalizing i with
  | nil => simp [rate]
  | cons j s ih => rw [List.cons_append,rate,rate,ih,finish_cons,mul_assoc]

omit [Fintype I] in
theorem rate_reverse (i x : I) (s : List I) :
    rate g i (s ++ [x]) = rate g x (s.reverse ++ [i]) := by
  induction s generalizing i with
  | nil => simp [rate,Prediction.jump_symm g i x]
  | cons j s ih =>
    rw [List.cons_append,rate,ih,List.reverse_cons,rate_append g x (s.reverse ++ [j]) [i],
      finish_append,mul_comm]
    simp [rate,Prediction.jump_symm g i j]

omit [Fintype I] in
theorem bare_cut (s t : List I) :
    bare g a b (s ++ x :: t) = bare g x a (x :: s.reverse) * bare g x b (x :: t) := by
  cases s with
  | nil =>
    simp only [List.nil_append,List.reverse_nil,bare,finish_nil,rate,true_and]
    by_cases ha : x = a <;> simp [ha]
  | cons i s =>
    have hr : rate g i (s ++ x :: t) = rate g x (s.reverse ++ [i]) * rate g x t := by
      rw [show s ++ x :: t = s ++ [x] ++ t by simp,rate_append,finish_append,rate_reverse]
      rfl
    have hf : finish i (s ++ x :: t) = finish x t := by rw [finish_append]; rfl
    have hh : finish x (s.reverse ++ [i]) = i := by rw [finish_append]; rfl
    simp only [List.cons_append,List.reverse_cons,bare,hf,hh,true_and,hr]
    by_cases ha : i = a <;> by_cases hb : finish x t = b <;> simp [ha,hb]

private theorem bare_start (x b : I) (H : List I → ℝ≥0∞) :
    (∑' w, bare g x b w * H w) = ∑' w, bare g x b (x :: w) * H (x :: w) := by
  rw [tsum_list,bare,zero_mul,zero_add,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  intro i _ hi
  simp [bare,hi]

/-- Following both legs out of x is the same as marking the time at x on one path. -/
theorem two_legs (a b x : I) (hF : Measurable F) :
    act (bare g x a) (act (bare g x b) F) = timed x (bare g a b) F := by
  funext q
  have hm (v) : Measurable fun y => bare g x b v * integrate v F y :=
    (measurable_integrate v hF).const_mul _
  have hv (u : List I) : integrate u (act (bare g x b) F) q =
      ∑' v, bare g x b v * integrate u (integrate v F) q := by
    unfold act
    rw [integrate_sum u hm]
    exact tsum_congr fun v => integrate_smul u (measurable_integrate v hF) _ q
  let h (w : List I) := bare g a b w * primitive x (integrate w F) q
  have hs (s t : List I) : bare g x a (x :: s.reverse) *
      (bare g x b (x :: t) * integrate (x :: s.reverse) (integrate (x :: t) F) q) =
        h (s ++ x :: t) := by
    rw [integrate,integrate_reverse s (measurable_integrate (x :: t) hF),← integrate_append,
      ← mul_assoc,← bare_cut]
  have he : act (bare g x a) (act (bare g x b) F) q = ∑' s, ∑' t, h (s ++ x :: t) := by
    rw [act]
    simp only [hv]
    rw [bare_start g x a,← (List.reverse_involutive.toPerm _).tsum_eq]
    refine tsum_congr fun s => ?_
    rw [bare_start g x b,← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => hs s t
  rw [he,tsum_cut,timed_eq x _ hF]
  exact tsum_congr fun w => by
    simp only [h,visits,integrate_primitive w x hF]
    ring

/-- The same identity with the two ordinary endpoints summed over windows. -/
theorem two_legs_mix (f h : I → ℝ) (x : I) (hF : Measurable F) :
    act (mix g (Pi.single x 1) f) (act (mix g (Pi.single x 1) h) F) =
      timed x (mix g f h) F := by
  have hs (v : I → ℝ) (H : Reading I) : act (mix g (Pi.single x 1) v) H = fun q =>
      ∑ b, ENNReal.ofReal (v b) * act (bare g x b) H q := by
    funext q
    rw [mix_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun j _ hj => by
      rw [Pi.single_eq_of_ne hj,ENNReal.ofReal_zero,zero_mul],Pi.single_eq_same,
      ENNReal.ofReal_one,one_mul]
  have hb (b : I) : Measurable (act (bare g x b) F) := measurable_act _ hF
  funext q
  rw [hs,hs,timed,mix_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg (ENNReal.ofReal (f a) * ·) ?_
  rw [Marks.act_sum _ Finset.univ (f := fun b r => ENNReal.ofReal (h b) * act (bare g x b) F r)
    fun b _ => (hb b).const_mul _]
  exact Finset.sum_congr rfl fun b _ => by
    rw [act_scale _ (hb b),two_legs g a b x hF]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed
end
