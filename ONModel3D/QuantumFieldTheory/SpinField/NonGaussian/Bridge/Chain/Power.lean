module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Action

/-! Iterate the word operator. Splitting off a bad chain costs at most its first marginal at each of the ordered labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
variable {I : Type} [DecidableEq I] {q r : I → ℝ} {a b : I} {u v : List I}
    {F H : (I → ℝ) → ℝ≥0∞}
variable {b c d : Kernel I} {M : ℝ≥0∞}

def iterate (b : Kernel I) : ℕ → Reading I → Reading I
  | 0, F => F
  | k+1, F => act b (iterate b k F)

omit [DecidableEq I] in
theorem part_le (h : b = c + d) : c ≤ b :=
  fun u => by rw [h,Pi.add_apply]; exact le_self_add

theorem split (c d : Kernel I) (F : Reading I) (q : I → ℝ) :
    act (c+d) F q = act c F q + act d F q := by simp only [act,Pi.add_apply,add_mul,tsum_add]

theorem iterate_mono (hb : b ≤ c) (k : ℕ) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → F s ≤ H s) :
    iterate b k F q ≤ iterate c k H q := by
  induction k generalizing q with
  | zero => exact hm _ hq hQ
  | succ k ih => exact act_mono hb hq hQ fun _ hr hu => ih hr hu

theorem capped (b : Kernel I) (hF : Measurable F) (k : ℕ)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → act b F s ≤ M * F s)
    (hq : 0 ≤ q) (hQ : q ≤ 1) : iterate b k F q ≤ M^k * F q := by
  induction k generalizing q with
  | zero => simp [iterate]
  | succ k ih =>
    refine (act_mono (le_refl b) hq hQ
      (H := fun r => M^k * F r) (fun s hs ht => ih hs ht)).trans ?_
    rw [act_scale _ hF,pow_succ,mul_assoc]
    exact mul_le_mul_right (hm _ hq hQ) _

variable [Countable I]

theorem measurable_iterate (b : Kernel I) (hF : Measurable F) (k : ℕ) :
    Measurable (iterate b k F) := by
  induction k with
  | zero => exact hF
  | succ k ih => exact measurable_act b ih

theorem marginal (h : b = c+d) (hF : Measurable F)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → act b F s ≤ M * F s)
    (k : ℕ) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    iterate b (k+1) F q ≤ iterate c (k+1) F q + ((k:ℝ≥0∞)+1) * M^k * act d F q := by
  induction k generalizing q with
  | zero => simp only [iterate,Nat.cast_zero,zero_add,pow_zero,one_mul,h,split,le_refl]
  | succ k ih =>
    let r : ℝ≥0∞ := ((k:ℝ≥0∞)+1) * M^k
    let H := fun s => iterate c (k+1) F s + r * act d F s
    have hl := act_mono (le_refl c) hq hQ (F := iterate b (k+1) F) (H := H)
      (fun _ hs ht => ih hs ht)
    have hd := act_mono (le_refl d) hq hQ (F := iterate b (k+1) F)
      (H := fun s => M^(k+1) * F s) (fun _ hs ht => capped _ hF _ hm hs ht)
    have hc : act c (act d F) q ≤ M * act d F q := by
      rw [act_comm c d hF,← act_scale d hF]
      exact act_mono (le_refl d) hq hQ fun _ hs ht =>
        (act_mono (part_le h) hs ht (fun _ _ _ => le_rfl)).trans (hm _ hs ht)
    unfold H at hl
    rw [act_add _ (measurable_iterate c hF _),act_scale _ (measurable_act d hF)] at hl
    rw [act_scale d hF] at hd
    rw [iterate,show act b = act (c+d) from congrArg act h,split]
    refine (add_le_add (hl.trans (add_le_add le_rfl (mul_le_mul_right hc r))) hd).trans_eq ?_
    rw [add_assoc,← mul_assoc r,← add_mul,Nat.cast_succ,add_mul _ 1,one_mul,pow_succ]
    unfold r
    rw [mul_assoc ((k:ℝ≥0∞)+1)]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
