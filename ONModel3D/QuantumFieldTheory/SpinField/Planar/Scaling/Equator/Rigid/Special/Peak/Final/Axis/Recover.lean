module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Ordered
public import Mathlib.Algebra.BigOperators.Fin

/-! Apply the second derivative formula successively on the three ordered axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis

open QFTInfra.Foundation (Point)
open MeasureTheory Set Filter Metric
open scoped Topology

variable {μ : Measure (Point 2)} {D : Fin 7 → Point 2 → Point 2 → ℝ}
    {K : Point 2 → Point 2 → ℝ} {x w z : Point 2} {A : ℝ}

theorem ramp_continuous : Continuous (Function.uncurry ramp) := by
  unfold Function.uncurry ramp
  fun_prop

theorem ramp_at (x : Point 2) (a b c : ℝ) :
    ramp x (triple a b c) =
      max (x 0-a) 0 * max (x 1-b) 0 * max (x 2-c) 0 := by
  rw [ramp,Fin.prod_univ_three]
  rfl

theorem Response.integrable (h : Response μ D) (x w : Point 2) :
    Integrable (fun z => ramp x z * D 6 z w) := by
  have hi : Continuous (fun z => ramp x z) := ramp_continuous.comp
    (continuous_const.prodMk continuous_id)
  apply (hi.mul (h.continuous 6 w)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) 1)
  intro z hz
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun hn => hz (by simp [h.support 6 z w hn])

theorem Response.recover (h : Response μ D) (x w : Point 2) :
    (∫ z, ramp x z * D 6 z w) = D 0 x w := by
  rw [ordered (h.integrable x w)]
  have hc (a b : ℝ) :
      (∫ c, ramp x (triple a b c) * D 6 (triple a b c) w) =
        max (x 0-a) 0 * max (x 1-b) 0 * D 4 (triple a b (x 2)) w := by
    simp only [ramp_at,mul_assoc]
    rw [integral_const_mul,integral_const_mul]
    have he : (∫ c, max (x 2-c) 0 * D 6 (triple a b c) w) =
        D 4 (triple a b (x 2)) w :=
      (last a b).integrate h (n := 4) (m := 5) rfl rfl rfl (x 2) w
    rw [he]
  have hb (a : ℝ) :
      (∫ b, max (x 0-a) 0 * max (x 1-b) 0 * D 4 (triple a b (x 2)) w) =
        max (x 0-a) 0 * D 2 (triple a (x 1) (x 2)) w := by
    simp only [mul_assoc]
    rw [integral_const_mul]
    exact congrArg (max (x 0-a) 0 * ·)
      ((middle a (x 2)).integrate h (n := 2) (m := 3) rfl rfl rfl (x 1) w)
  simp only [hc,hb]
  have ha : (∫ a, max (x 0-a) 0 * D 2 (triple a (x 1) (x 2)) w) =
      D 0 (triple (x 0) (x 1) (x 2)) w :=
    (first (x 1) (x 2)).integrate h (n := 0) (m := 1) rfl rfl rfl (x 0) w
  exact ha.trans (congrArg (fun z => D 0 z w) (ext rfl rfl rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis
end
