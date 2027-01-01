module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Box
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every inner patch and its double fit both the moving physical
unit and the common test ball, including at very small radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

namespace Box

variable (b : Box d u R ℓ x)
include b

theorem coordinate : Q d.s x ≤ d.s*ℓ^2 :=
  mul_le_mul_of_nonneg_left ((quadratic_norm _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith only [b.radius,b.large]) 2)) b.curvature_pos.le

theorem D_le : D d.s x ≤ 2 := by
  unfold Source.Motion.D
  linarith only [b.coordinate,b.curvature_small]

theorem exponent : exp d.t ∈ Icc (1:ℝ) 3 :=
  ⟨one_le_exp b.valid.time.1,(exp_le_exp.mpr b.valid.time.2).trans exp_one_lt_three.le⟩

theorem gain : U d.s x u ∈ Icc (1:ℝ) 2 := by
  have hp := Q_nonneg b.curvature_pos.le x
  have hh := le_add_of_nonneg_right (a := (1:ℝ)) (mul_nonneg (sq_nonneg u) hp)
  exact ⟨(one_le_div (one_pos.trans_le hh)).mpr
    (add_le_add_right (mul_le_of_le_one_left hp (pow_le_one₀ b.motion.1 b.motion.2)) 1),
    (div_le_self (D_pos b.curvature_pos.le x).le hh).trans b.D_le⟩

theorem unit_bound : unit d u x ∈ Icc (1:ℝ) 6 := by
  rw [unit,Source.Gate.scale,width_one b.curvature_pos b.one,mul_one]
  exact ⟨one_le_mul_of_one_le_of_one_le b.exponent.1 b.gain.1,
    (mul_le_mul b.exponent.2 b.gain.2 (zero_le_one.trans b.gain.1) (by norm_num)).trans_eq
      (by norm_num)⟩

theorem speed : (tile d u R x).speed ∈ Icc (1:ℝ) 6 := by
  change exp d.t*J d.s x u ∈ _
  have h := one_le_J b.curvature_pos.le b.motion x
  have hj := (div_le_self (D_pos b.curvature_pos.le x).le
    (le_add_of_nonneg_right (mul_nonneg b.motion.1 (Q_nonneg b.curvature_pos.le x)))).trans b.D_le
  exact ⟨one_le_mul_of_one_le_of_one_le b.exponent.1 h,
    (mul_le_mul b.exponent.2 hj (zero_le_one.trans h) (by norm_num)).trans_eq (by norm_num)⟩

theorem sensor : 1000*(tile d u R x).width ≤ 1/100 := by
  have hs := b.curvature_pos
  have hh := b.valid.thin.positive
  have hr : d.s ≤ √d.s := le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hs.le b.one)
  have h₁ : d.h ≤ d.s^3 := b.narrow.trans (pow_le_pow_of_le_one hs.le b.one (by decide))
  have h₂ := (mul_le_mul b.exponent.2 b.gain.2 (zero_le_one.trans b.gain.1) (by norm_num))
  have h₃ : d.s^2 ≤ (1/10000:ℝ)^2 := pow_le_pow_left₀ hs.le b.curve _
  have h₄ := mul_le_mul_of_nonneg_right h₃ hs.le
  change 1000*(d.h*breadth d.t d.s x u) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁
    ((Radial.breadth_bound _ hs b.motion x).trans (div_le_div_of_nonneg_right h₂
      (sqrt_nonneg _))) (breadth_pos _ hs _ b.motion.1).le (by positivity))
    (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr hs)]
  linarith only [h₄,hr,hs]

theorem patch : Patch (tile d u R x) (1/4) := by
  refine ⟨b.curvature_pos,b.motion,⟨b.valid.thin.positive,b.valid.thin.sensor⟩,
    b.extent,?_,rfl,?_,rfl,b.sensor.trans (by norm_num)⟩
  · change 1000*side R ≤ ‖x‖
    linarith only [b.relative_side,b.center.1,b.positive]
  change 1000*side R*(tile d u R x).speed ≤ _
  linarith only [mul_le_mul b.fits b.speed.2 (zero_le_one.trans b.speed.1)
    (by norm_num : (0:ℝ) ≤ 1/10^5)]

theorem wide : Patch (tile d u R x).double (unit d u x) := by
  have e := b.patch
  refine ⟨e.curve,e.time,e.sensor,mul_pos two_pos e.positive,?_,e.rate,?_,e.scale,?_⟩
  · change 1000*(2*side R) ≤ ‖x‖
    linarith only [b.relative_side,b.center.1,b.positive]
  · change 1000*(2*(tile d u R x).side)*(tile d u R x).speed ≤ _
    linarith only [e.size,b.unit_bound.1]
  exact e.narrow.trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans b.unit_bound.1)

end Box
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
