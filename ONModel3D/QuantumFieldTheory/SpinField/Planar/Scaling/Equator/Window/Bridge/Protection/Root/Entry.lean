module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Free

/-! Expose the first pairing choice in the safe vacuum. The
truncation by the number of edge copies only concerns the moving
leg. A closed leg may be paid by the entire safe vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (g : Graph I E) (B S : I → Prop) (c : Fin 2) (x a : I) (k : ℕ) (n : Config E)

def vacuum : Reading I := fun q =>
  ∑' n : Config E, if Safe g B S n then Colour.weight g q n else 0

def item : Reading I := fun q =>
  if count n < k ∧ Free g B S n c a then 2 * leg g n c x a q else 0

def active : Reading I := fun q => ∑' n, item g B S c x a k n q

def share : Reading I := fun q =>
  if count n < k ∧ Free g B S n c a then release g n c x a q else 0

theorem measurable_weight : Measurable fun q => Colour.weight g q n := by
  simp_rw [← value_empty g n 0]
  exact (continuous_value g n 0 _).measurable.ennreal_ofReal

theorem measurable_vacuum : Measurable (vacuum g B S) := by
  refine Measurable.tsum fun n => ?_
  by_cases hn : Safe g B S n
  · simp only [ite_eq_left hn]
    exact measurable_weight g n
  simp only [ite_eq_right hn]
  exact measurable_const

theorem measurable_item : Measurable (item g B S c x a k n) := by
  unfold item
  split
  · exact (measurable_leg g n c x a).const_mul _
  exact measurable_const

theorem measurable_active : Measurable (active g B S c x a k) :=
  Measurable.tsum fun _ => measurable_item ..

theorem measurable_share : Measurable (share g B S c x a k n) := by
  unfold share
  split
  · exact measurable_release g n c x a
  exact measurable_const

theorem item_eq {q : I → ℝ} (hq : 0 ≤ q) :
    item g B S c x a k n q =
      primitive a (fun p => (base g n c x a : ℝ≥0∞) * share g B S c x a k n p) q := by
  by_cases h : count n < k ∧ Free g B S n c a
  · simp only [item,share,ite_eq_left h,leg_eq g n c x a hq]
    have hm := integrate_smul [a] (measurable_release g n c x a) (base g n c x a) q
    rw [← mul_assoc,ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact hm.symm
  simp [item,share,h,primitive]

theorem active_eq {q : I → ℝ} (hq : 0 ≤ q) :
    active g B S c x a k q =
      primitive a (fun p => ∑' n, (base g n c x a : ℝ≥0∞) * share g B S c x a k n p) q := by
  have hm := integrate_sum [a] (f := fun n p =>
    (base g n c x a : ℝ≥0∞) * share g B S c x a k n p)
    (fun n => (measurable_share g B S c x a k n).const_mul _) q
  exact (tsum_congr fun n => item_eq g B S c x a k n hq).trans hm.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
end
