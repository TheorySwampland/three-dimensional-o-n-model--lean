module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Pair

/-! Bound each color by the same ordinary bridge avoiding the
protected set. A common truncation then restores the full squared
radius at any source in the distant set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (g : NonGaussian.Bridge.Graph I E) (B S : I → Prop) (c : Fin 2) (x a : I) (k : ℕ) (n : Config E)

theorem walk (k : ℕ) (a : I) {q : I → ℝ} (hq : 0 ≤ q) :
    active g B S c x a k q ≤ act (restricted g B a x) (vacuum g B S) q := by
  induction k generalizing a q with
  | zero => simp [active,item]
  | succ k ih =>
    by_cases ha : B a
    · have he (n : Config E) : ¬ Free g B S n c a := fun h => h.out ha
      simp [active,item,he]
    rw [first g ha x (measurable_vacuum g B S)]
    refine (step g B S c x a k hq).trans ?_
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      mul_le_mul_right (ih j (NonGaussian.Bridge.Sector.update_nonneg hq a ht.1.le)) _)

theorem circle (hx : S x) {q : I → ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal (q x) * vacuum g B S q ≤
      act (restricted g B x x) (vacuum g B S) q := by
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [two_mul (act ..)]
  conv_lhs =>
    rw [vacuum,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let k := s.sup count + 1
  refine le_trans ?_ (add_le_add (walk g B S 0 x k x hq) (walk g B S 1 x k x hq))
  rw [active,active,← tsum_add]
  refine le_trans ?_ (sum_le_tsum s)
  refine Finset.sum_le_sum fun n hn => ?_
  have hk : count n < k := Nat.lt_succ_of_le (Finset.le_sup (f := count) hn)
  by_cases he : Safe g B S n
  · have hf (c : Fin 2) := Free.of_source he hx c
    simp only [item,hk,hf,true_and,ite_true,ite_eq_left he]
    rw [← mul_add,pair g n x hq]
  rw [ite_eq_right he,mul_zero,mul_zero]
  exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
