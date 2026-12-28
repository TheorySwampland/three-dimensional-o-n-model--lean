module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Trace

/-! On a clear pair, the second inner list misses both remaining
segments of the first pair. The entire first list up to the second
cut misses the two final segments of the second pair. These are the
two separate support checks needed for the common table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}
variable {D H : I → Prop} {T : Test I} {x y : I} {U V : I × I}

theorem tail_product (a b : I × I) (hp : 0 ≤ p) (hq : After v 1 q) :
    tail g a b p v ≤ tail g a b (p*q) [] := by
  refine tsum_le_tsum fun u => tsum_le_tsum fun w => ?_
  have h₀ : Unmet (u++w) [] := by simp [Unmet]
  rw [ite_eq_left h₀]
  by_cases h : Unmet (u++w) v
  · rw [ite_eq_left h,mul_comm p q]
    exact mul_le_mul_right (move_on g (F := 1) (G := 1) hp hq.nonneg hq.le
      (fun i hi => hq.off i (h i hi)) (fun _ _ => le_rfl)) _
  rw [ite_eq_right h]
  exact bot_le

theorem tail_le (a b : I × I) (p : I → ℝ) (v : List I) :
    tail g a b p v ≤ tail g a b p [] := by
  refine tsum_le_tsum fun u => tsum_le_tsum fun w => ?_
  have h₀ : Unmet (u++w) [] := by simp [Unmet]
  rw [ite_eq_left h₀]
  split
  · exact le_rfl
  · exact bot_le

/-- The comparison already holds before the two pairs are allowed to
choose any other assignments of their terminal labels. -/
theorem joint (hT : Local D T) :
    clear g D H T x y U V ≤ screened g D H T x y
      (fun z w t => tail g z U t [] * tail g w V t []) := by
  unfold clear screened inner
  apply traced_le g zero_le_one
  intro z i _ p _ hp
  apply traced_le g zero_le_one
  intro w j _ q hj hq
  apply traced_product g hp.nonneg hq
  · intro a k r s hk
    exact ite_eq_right (fun hu => hk hu.2)
  · intro a k r s hk hs
    by_cases h : T p r s
    · have h' := hT p r s q (fun x hx => hq.off x (fun h => hx (hj x h))) h
      rw [ite_eq_left (And.intro h hk),ite_eq_left h']
      refine mul_le_mul' (tail_product g a U hs.nonneg hq) ?_
      rw [mul_comm s q]
      exact tail_product g w V hq.nonneg (hp.append hs)
    rw [ite_eq_right (show ¬ (T p r s ∧ Unmet k j) from fun h' => h h'.1)]
    exact bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
