module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Raised
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Kernel

/-! The part of the vacuum whose marked loops avoid the protected
set. It suffices that a rooted loop can be extracted from this
weight. The remaining configuration can then be enlarged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection

open MeasureTheory NonGaussian
open NonGaussian.Bridge.Chain NonGaussian.Bridge.Chain.Marks
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : NonGaussian.Bridge.Graph I E)
    {B S : I → Prop} {v q : I → ℝ} {W : Reading I}

def restricted (B : I → Prop) (a b : I) : Kernel I := fun u =>
  if ∀ i ∈ u, ¬ B i then bare g a b u else 0

def generator (B : I → Prop) (v : I → ℝ) : Kernel I :=
  Site.blend (fun x => ENNReal.ofReal (v x)) fun x => restricted g B x x

structure Barrier (B S : I → Prop) (W : Reading I) : Prop where
  measurable : Measurable W
  bound : ∀ q, 0 ≤ q → q ≤ 1 → W q ≤ Z g q
  large : ∀ q, 0 ≤ q → q ≤ 1 → Z g q ≤ 2 * W q
  rooted : ∀ q, 0 ≤ q → q ≤ 1 → ∀ x, S x →
    ENNReal.ofReal (q x) * W q ≤ act (restricted g B x x) W q

theorem generator_off (B : I → Prop) (v : I → ℝ) : Off B (generator g B v) := by
  intro u hu
  by_contra ha
  exact hu (by simp [generator,Site.blend,restricted,ha])

omit [DecidableEq I] in
theorem amount_nonneg (hv : 0 ≤ v) (hq : 0 ≤ q) : 0 ≤ amount v q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hq i)

omit [DecidableEq I] in
theorem amount_expand (hv : 0 ≤ v) (hq : 0 ≤ q) (w : ℝ≥0∞) :
    ENNReal.ofReal (amount v q) * w =
      ∑ x, ENNReal.ofReal (v x) * (ENNReal.ofReal (q x) * w) := by
  rw [amount,ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hv i) (hq i),Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (hv i),mul_assoc]

theorem generator_le (B : I → Prop) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    act (generator g B v) (Z g) q ≤ ENNReal.ofReal (amount v q) * Z g q := by
  rw [generator,Site.act_blend,amount_expand hv hq]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _
  rw [← Long.Cone.Full.self_act g hq]
  refine tsum_le_tsum fun u => mul_le_mul_left ?_ _
  unfold restricted
  split
  · exact le_rfl
  exact zero_le

variable {g}

theorem Barrier.le_generator (h : Barrier g B S W) (hv : 0 ≤ v)
    (hs : ∀ x, ¬ S x → v x = 0) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ENNReal.ofReal (amount v q) * W q ≤ act (generator g B v) W q := by
  rw [generator,Site.act_blend,amount_expand hv hq]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : S x
  · exact mul_le_mul_right (h.rooted q hq hu x hx) _
  rw [hs x hx,ENNReal.ofReal_zero,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
end
