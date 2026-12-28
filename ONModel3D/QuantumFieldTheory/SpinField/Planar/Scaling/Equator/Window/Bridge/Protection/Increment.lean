module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A nonnegative increment of the time penalty is bounded from
both sides by adding one rooted loop. The upper comparison pays a
quadratic error in the increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection

open MeasureTheory NonGaussian
open NonGaussian.Bridge.Chain NonGaussian.Bridge.Chain.Marks
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] {v q : I → ℝ}

def error (v : I → ℝ) := ENNReal.ofReal (Real.exp (amount v 1 ^ 2))

theorem exp_upper {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    Real.exp x ≤ Real.exp (y^2) * (1 + x) := by
  have h : 1 ≤ (1+x) * Real.exp (x^2-x) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x^2-x))
      (show 0 ≤ 1+x by positivity)
    linarith only [he,pow_nonneg hx 3]
  have ht := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  rw [one_mul,mul_assoc,← Real.exp_add,sub_add_cancel,mul_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ hx hy 2)) (by positivity))

theorem tilt_add (u v : I → ℝ) (F : Reading I) (q : I → ℝ) :
    tilt (u+v) F q = ENNReal.ofReal (Real.exp (amount v q)) * tilt u F q := by
  have he : amount (u+v) q = amount v q + amount u q := by
    simp only [amount,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_comm]
  rw [tilt,tilt,he,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]

variable [DecidableEq I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
    {B S : I → Prop} {W : Reading I}

omit [DecidableEq I] in
private theorem inc (u : I → ℝ) (F G : Reading I)
    (h : ENNReal.ofReal (amount v q) * F q ≤ G q) :
    (1 + ENNReal.ofReal (amount v q)) * tilt u F q ≤ tilt u F q + tilt u G q := by
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  rw [tilt,tilt,mul_left_comm]
  exact mul_le_mul_right h _

theorem Barrier.up (h : Barrier g B S W) (u : I → ℝ) (hv : 0 ≤ v)
    (hs : ∀ x, ¬ S x → v x = 0) (hq : 0 ≤ q) (hu : q ≤ 1) :
    tilt (u+v) W q ≤ error v * (tilt u W q + tilt u (act (generator g B v) W) q) := by
  rw [tilt_add]
  have hh := ENNReal.ofReal_le_ofReal (exp_upper (amount_nonneg hv hq) (amount_mono hv hu))
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_add zero_le_one
    (amount_nonneg hv hq),ENNReal.ofReal_one] at hh
  refine (mul_le_mul_left hh _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (inc u _ _ (h.le_generator hv hs hq hu)) _

theorem down (g : NonGaussian.Bridge.Graph I E) (B : I → Prop) (u : I → ℝ)
    (hv : 0 ≤ v) (hq : 0 ≤ q) :
    tilt u (Z g) q + tilt u (act (generator g B v) (Z g)) q ≤ tilt (u+v) (Z g) q := by
  have he := ENNReal.ofReal_le_ofReal (Real.add_one_le_exp (amount v q))
  rw [ENNReal.ofReal_add (amount_nonneg hv hq) zero_le_one,ENNReal.ofReal_one,add_comm] at he
  rw [tilt_add]
  refine le_trans ?_ (mul_le_mul_left he _)
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  rw [tilt,tilt,mul_left_comm (ENNReal.ofReal (amount v q))]
  exact mul_le_mul_right (generator_le g B hv hq) _

theorem Barrier.step (h : Barrier g B S W) {u k l c}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : ∀ x, ¬ S x → v x = 0)
    (hkl : ∀ p, Clean B p → act k (tilt u W) p ≤ c * act l (tilt u (Z g)) p)
    (hq : Clean B q) :
    act k (tilt (u+v) W) q ≤ error v * c * act l (tilt (u+v) (Z g)) q := by
  let A := generator g B v
  have hW := measurable_tilt u h.measurable
  have hZ := measurable_tilt u (measurable_Z g)
  have hc := (generator_off g B v).raised u |>.mono hq hkl
  rw [act_scale _ (measurable_act l hZ)] at hc
  have he := add_le_add (hkl q hq) hc
  rw [← mul_add,← interchange hu A k h.measurable hq.1,
    ← interchange hu A l (measurable_Z g) hq.1,
    ← act_add k hW,← act_add l hZ] at he
  have hf : Measurable fun p => tilt u W p + tilt u (act A W) p :=
    hW.add (measurable_tilt u (measurable_act A h.measurable))
  rw [mul_assoc]
  refine (Marks.below k hq.1 fun p hp hp' => h.up u hv hs hp (hp'.trans hq.2.1)).trans ?_
  rw [act_scale k hf]
  exact mul_le_mul_right (he.trans (mul_le_mul_right
    (Marks.below l hq.1 fun _ hp _ => down g B u hv hp) c)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection
end
