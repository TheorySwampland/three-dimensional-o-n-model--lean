module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Sensor.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pointwise and averaged bounds before restoring the volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

namespace Raw.Tile

variable {P T : Tile} {B L R a C D₀ H : ℝ} {q z p x : Point 2}

def fee (C D₀ L H : ℝ) := 64*C*H+20000*cost C D₀ L

def Compare (L A : ℝ) :=
  ∀ {P T : Tile} {B a R : ℝ} {q : Point 2}, Paired P T B a R → P.Regular B L q →
    T.Regular B L q → ∀ z : Point 2, ‖z‖ ≤ 1 → ∀ w, |P.test z w - T.test z w| ≤ A*(a*R^3)

namespace Paired

variable (e : Paired P T B a R) (f : P.Regular B L q) (g : T.Regular B L q)
    (hc : 0 ≤ C) (hd : 0 ≤ D₀) (hH : 0 ≤ H) (hf : UniformForm C)
    (hw : UniformWeight D₀)
    (hm : ∀ v ∈ Patch.domain, ∀ w ∈ Patch.domain,
      dist (Patch.model v) (Patch.model w) ≤ H*dist v w)

include e f g hc hd hH hf hw hm

theorem direct (hz : ‖z‖ ≤ 1) (w : Point 2) (hp : ‖p‖ ≤ 768)
    (hx : ‖P.index (w-P.width • p)‖ ≤ 1) :
    |P.body z w p-T.body z w p| ≤ fee C D₀ L H*(a*R^3) := by
  let y := P.index (w-P.width • p)
  refine (abs_sub_le _ (T.transverse z (T.sample y) p) _).trans
    ((add_le_add (show |P.body z w p-T.transverse z (T.sample y) p| ≤ 64*C*H*(a*R^3) from ?_)
      (e.nearby hc hd hf hw hz w hp hx g)).trans_eq (by unfold fee; ring))
  change |weight z y * Source.Motion.form (P.input y) p - _| ≤ _
  rw [transverse,g.index_sample,← mul_sub,abs_mul]
  have hs := e.left.input_bound e.right hH hm hx
  have hj := (hf _ (f.bounded y hx) p).2 _ (g.bounded y hx)
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ e.left.large
    (by decide : 2 ≤ 3)) e.left.pos.le
  refine (mul_le_mul (weight_bound hz y)
    (hj.trans (mul_le_mul_of_nonneg_left (hs.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
        (by norm_num : (0:ℝ) ≤ 8)) hH)) hc))
    (abs_nonneg _) (by norm_num)).trans_eq ?_
  ring

theorem both (hz : ‖z‖ ≤ 1) (w : Point 2) (hp : ‖p‖ ≤ 768) :
    |P.body z w p-T.body z w p| ≤ fee C D₀ L H*(a*R^3) := by
  rcases le_total ‖P.index (w-P.width • p)‖ 1 with hx|hx
  · exact e.direct f g hc hd hH hf hw hm hz w hp hx
  rcases le_total ‖T.index (w-T.width • p)‖ 1 with hy|hy
  · rw [abs_sub_comm]
    exact e.reverse.direct g f hc hd hH hf hw hm hz w hp hy
  simp only [body,weight_zero z hx,weight_zero z hy,zero_mul,sub_self,abs_zero]
  have hu := e.left.pos
  have hr := e.left.radius
  have hl := zero_le_one.trans f.cost
  unfold fee cost
  positivity

end Paired

theorem compare_average (L : ℝ) : ∃ A ≥ (1:ℝ), Compare L A := by
  obtain ⟨C,hC,hf⟩ := uniform_form
  obtain ⟨D₀,hD,hw⟩ := uniform_weight
  obtain ⟨H,hH,hm⟩ := Patch.model_uniform
  let S := closedBall (0:Point 2) 768
  refine ⟨max 1 (fee C D₀ L H * volume.real S),le_max_left ..,?_⟩
  intro P T B a R q e f g z hz w
  have he (U : Tile) (u : U.Regular B L q) : U.test z w = ∫ p in S, U.body z w p := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    exact u.body_zero (le_of_not_ge (by simpa only [S,mem_closedBall,dist_zero_right] using hp)) _ _
  rw [he P f,he T g,← integral_sub (f.body_integrable hz w).integrableOn
    (g.body_integrable hz w).integrableOn,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := fee C D₀ L H * (a*R^3)) measure_closedBall_lt_top ?_).trans ?_
  · intro p hp
    rw [Real.norm_eq_abs]
    exact e.both f g (zero_le_one.trans hC) (zero_le_one.trans hD) (zero_le_one.trans hH)
      hf hw hm hz w (by simpa only [S,mem_closedBall,dist_zero_right] using hp)
  exact le_trans (le_of_eq (by rw [mul_right_comm]))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg e.left.pos.le (pow_pos e.left.radius _).le))

end Raw.Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
