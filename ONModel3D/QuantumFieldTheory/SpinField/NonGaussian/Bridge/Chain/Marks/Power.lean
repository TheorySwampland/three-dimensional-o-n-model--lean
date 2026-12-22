module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Marginal

/-! A single-chain time moment bounds the corresponding moment of every fixed number of chains. No conditional independence is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

theorem iterate_add (b : Kernel I) (k : ℕ) (hf : Measurable F) (H : Reading I) (q : I → ℝ) :
    iterate b k (fun r => F r + H r) q = iterate b k F q + iterate b k H q := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [iterate,funext ih,act_add _ (measurable_iterate _ hf _)]
    rfl

omit [Fintype I] in
theorem iterate_le (hf : Measurable F) (h : ∀ r, 0 ≤ r → r ≤ 1 → act b F r ≤ F r)
    (k : ℕ) (hq : 0 ≤ q) (hu : q ≤ 1) : iterate b k F q ≤ F q := by
  have he := capped b hf k (M := 1) (fun r hr ht => by simpa using h _ hr ht) hq hu
  simpa using he

theorem many_next (v : I → ℝ≥0∞) (k m : ℕ) (hf : Measurable F)
    (h : ∀ r, 0 ≤ r → r ≤ 1 → act b F r ≤ F r) (hq : 0 ≤ q) (hu : q ≤ 1) :
    many b v (k+1) m F q ≤ 2^m * (many b v 1 m F q + many b v k m F q) := by
  let G := fun r => lag v q r ^ m * F r
  have hg : Measurable G := ((measurable_lag v q).pow_const m).mul hf
  rw [many_eq _ _ (k+1) _ hf hq,iterate]
  calc
    _ ≤ act b (fun r => 2^m * (G r + many b v k m F r)) q := by
      refine below _ hq fun r hr hq' => ?_
      rw [many_eq _ _ _ _ hf hr]
      have ha : Measurable (fun _ : I → ℝ => lag v q r ^ m) := measurable_const
      have hb : Measurable (fun s => lag v q r ^ m * F s) := ha.mul hf
      refine le_trans (iterate_below b k hr (H := fun s => 2^m *
        (lag v q r ^ m * F s + lag v r s ^ m * F s)) ?_) ?_
      · intro s _ hs
        rw [lag_add _ hq' hs,← add_mul,← mul_assoc]
        exact mul_le_mul_left (add_pow ..) _
      rw [iterate_scale _ _ (show Measurable (fun s => lag v q r ^ m * F s +
          lag v r s ^ m * F s) from hb.add (((measurable_lag v r).pow_const m).mul hf)),
        iterate_add _ _ hb,iterate_scale _ _ hf]
      exact mul_le_mul_right (add_le_add
        (mul_le_mul_right (iterate_le hf h k hr (hq'.trans hu)) _) le_rfl) _
    _ = 2^m * (act b G q + act b (many b v k m F) q) := by
      have hm : Measurable (many b v k m F) := counted_measurable _ _ _ _ hf
      rw [act_scale _ (show Measurable (fun r => G r + many b v k m F r) from hg.add hm),
        act_add _ hg]
    _ ≤ _ := by
      rw [many_eq _ _ 1 _ hf hq]
      exact mul_le_mul_right (add_le_add le_rfl (many_drop _ _ _ hf h hq hu)) _

theorem many_bound (v : I → ℝ≥0∞) (k m : ℕ) (hf : Measurable F)
    (h : ∀ r, 0 ≤ r → r ≤ 1 → act b F r ≤ F r) (hq : 0 ≤ q) (hu : q ≤ 1) :
    many b v k m F q ≤ (2^m * 2)^k * (F q + many b v 1 m F q) := by
  induction k with
  | zero =>
    rw [many_eq _ _ _ _ hf hq,iterate,pow_zero,one_mul]
    simp only [lag,sub_self,ENNReal.ofReal_zero,mul_zero,Finset.sum_const_zero]
    cases m with
    | zero => simp
    | succ m => simp
  | succ k ih =>
    refine (many_next v k m hf h hq hu).trans ?_
    rw [pow_succ',mul_assoc,mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [two_mul]
    have hh : (1:ℝ≥0∞) ≤ 2^m*2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by norm_num)
    exact add_le_add (le_add_self.trans (le_mul_of_one_le_left' (one_le_pow₀ hh))) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
