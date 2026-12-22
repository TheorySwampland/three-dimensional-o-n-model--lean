module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Count

/-! Move unused ordinary chains past all the marked ones. This comparison keeps the full time powers on their original marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

theorem counted_comm (b c : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ)
    (S : Finset J) (hf : Measurable F) :
    act c (counted b v k S F) = counted b v k S (act c F) := by
  induction k generalizing S with
  | zero =>
    rw [counted,counted]
    split
    · rfl
    exact funext (act_zero c)
  | succ k ih =>
    funext q
    rw [counted,counted,act_sum _ _ (f := fun U => act (assigned v U b) (counted b v k (S \ U) F))
      (fun _ _ => measurable_act _ (counted_measurable _ _ _ _ hf))]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [act_comm c _ (counted_measurable _ _ _ _ hf),ih]

theorem counted_mono (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (S : Finset J)
    (hf : Measurable F) (hh : Measurable H) (hq : 0 ≤ q)
    (he : ∀ r, 0 ≤ r → r ≤ q → F r ≤ H r) :
    counted b v k S F q ≤ counted b v k S H q := by
  rw [counted_eq _ _ _ _ hf hq,counted_eq _ _ _ _ hh hq]
  exact iterate_below b k hq fun r hr hu => mul_le_mul_right (he _ hr hu) _

def many (b : Kernel I) (v : I → ℝ≥0∞) (k m : ℕ) (F : Reading I) :=
  counted b (fun _ => v) k (Finset.univ : Finset (Fin m)) F

theorem many_eq (b : Kernel I) (v : I → ℝ≥0∞) (k m : ℕ) (hf : Measurable F) (hq : 0 ≤ q) :
    many b v k m F q = iterate b k (fun r => lag v q r ^ m * F r) q := by
  simp only [many,counted_eq _ _ _ _ hf hq,price,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

theorem many_drop (v : I → ℝ≥0∞) (k m : ℕ) (hf : Measurable F)
    (h : ∀ r, 0 ≤ r → r ≤ 1 → act b F r ≤ F r) (hq : 0 ≤ q) (hu : q ≤ 1) :
    act b (many b v k m F) q ≤ many b v k m F q := by
  rw [many,counted_comm _ _ _ _ _ hf]
  exact counted_mono _ _ _ _ (measurable_act _ hf) hf hq fun r hr hh => h r hr (hh.trans hu)

theorem add_pow (x y : ℝ≥0∞) (m : ℕ) :
    (x+y)^m ≤ 2^m * (x^m+y^m) := by
  rcases le_total x y with h|h
  · exact (pow_le_pow_left' ((add_le_add_left h y).trans_eq (two_mul y).symm) m).trans
      ((mul_pow (2:ℝ≥0∞) y m).le.trans (mul_le_mul_right le_add_self _))
  exact (pow_le_pow_left' ((add_le_add_right h x).trans_eq (two_mul x).symm) m).trans
    ((mul_pow (2:ℝ≥0∞) x m).le.trans (mul_le_mul_right le_self_add _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
