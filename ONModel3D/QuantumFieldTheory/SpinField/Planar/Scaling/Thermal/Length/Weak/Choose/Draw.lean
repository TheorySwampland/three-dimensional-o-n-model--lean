module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Mono
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Revive

/-! The same finite family of approaches can be tested against
different measurable continuations. The linear operations below retain
both the threshold and the strict-prefix rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Choose

variable {I E α D : Type} (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
    [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    (q : I → ℝ) (a b : I)

def draw (F : α → I → (I → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ z ∈ Z, ENNReal.ofReal (f z) * bill Z f A Q G q a b z (F z)

variable {Z f A Q G q a b}

theorem draw_mono (hq : 0 ≤ q) (ha : ∀ z ∈ Z, ¬ A z a)
    {F H : α → I → (I → ℝ) → ℝ≥0∞}
    (h : ∀ z ∈ Z, ∀ j r, At G q b (A z) j r → F z j r ≤ H z j r) :
    draw Z f A Q G q a b F ≤ draw Z f A Q G q a b H :=
  Finset.sum_le_sum fun z hz => mul_le_mul_right (bill_mono G hq (ha z hz) (h z hz)) _

theorem draw_mul (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
    (G : Bridge.Graph I E) (q : I → ℝ) (a b : I) (c : ℝ≥0∞)
    {F : α → I → (I → ℝ) → ℝ≥0∞} (hm : ∀ z j, Measurable (F z j)) :
    draw Z f A Q G q a b (fun z j r => c * F z j r) = c * draw Z f A Q G q a b F := by
  rw [draw,draw,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_left_comm c,bill,bill,← ENNReal.tsum_mul_left (a := c)]
  refine congrArg (ENNReal.ofReal (f z) * ·) (tsum_congr fun p => ?_)
  have he : Measurable (fun h : History I => F z p.val.2 (h 0)) :=
    (hm _ _).comp (measurable_pi_apply 0)
  rw [arrival_const_mul G _ _ _ _ _ he,mul_left_comm]

theorem draw_sum (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
    (G : Bridge.Graph I E) (q : I → ℝ) (a b : I) (T : Finset D)
    {F : D → α → I → (I → ℝ) → ℝ≥0∞} (hm : ∀ i z j, Measurable (F i z j)) :
    draw Z f A Q G q a b (fun z j r => ∑ i ∈ T, F i z j r) =
      ∑ i ∈ T, draw Z f A Q G q a b (F i) := by
  unfold draw
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum]
  unfold bill
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine congrArg (ENNReal.ofReal (f z) * ·) (tsum_congr fun p => ?_)
  rw [← Finset.mul_sum, arrival_sum G T _ _ _ _
    (F := fun i t => F i z p.val.2 (t 0)) (fun i => (hm _ _ _).comp (measurable_pi_apply 0))]

theorem draw_add (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
    (G : Bridge.Graph I E) (q : I → ℝ) (a b : I)
    {F H : α → I → (I → ℝ) → ℝ≥0∞}
    (hf : ∀ z j, Measurable (F z j)) (hh : ∀ z j, Measurable (H z j)) :
    draw Z f A Q G q a b (fun z j r => F z j r + H z j r) =
      draw Z f A Q G q a b F + draw Z f A Q G q a b H := by
  let M (i : Bool) := if i then F else H
  have hm (i z j) : Measurable (M i z j) := by
    cases i
    · exact hh z j
    · exact hf z j
  simpa only [Fintype.sum_bool,M,ite_true,Bool.false_eq_true,ite_false] using
    draw_sum Z f A Q G q a b Finset.univ hm

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
