module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gram

/-!
# The phase partition inequality in an arbitrary angular background

The two halves use different feature maps. Applying Cauchy–Schwarz
before reversing the double-angle map retains the zero-background
partition function in the estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

open ReflectionKernel

private theorem cross_le {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (a b : E → C(X,ℝ)) :
    ReflectionKernel.integral μ 2 a b 1 1 ^ 2 ≤ ReflectionKernel.integral μ 2 a a 1 1 * ReflectionKernel.integral μ 2 b b 1 1 := by
  let r : C(X,X ⊕ X) := ⟨Sum.inl, continuous_inl⟩
  let s : C(X,X ⊕ X) := ⟨Sum.inr, continuous_inr⟩
  let c : E → C(X ⊕ X,ℝ) := fun i =>
    ⟨Sum.elim (a i) (b i), Continuous.sumElim (a i).continuous (b i).continuous⟩
  have h := pairing_sq_le zero_le_two c (functional μ 1 r) (functional μ 1 s)
  simp only [pairing_functional] at h
  exact h (integral_comm μ 2 b a 1 1)

def feature (q : E → Charge I) (A : E → ℝ) (v : E → Circle)
    (e : E) : C(I → Circle,ℝ) := Real.sqrt (A e) • realTest (q e) (v e)

omit [Fintype I] [Fintype E] in
theorem phase_entry (q : E → Charge I) (hA : ∀ e, 0 ≤ A e)
    (v w : E → Circle) (x y : I → Circle) (e : E) :
    A e * re (q e (x/y) * (v/w) e) + A e * re (q e (x*y) * (v*w) e) =
      2 * (feature q A v e x * feature q A w e y) := by
  have hd : q e (x/y) * (v/w) e = (q e x * v e) / (q e y * w e) := by
    rw [map_div, Pi.div_apply, div_mul_div_comm]
  have hm : q e (x*y) * (v*w) e = (q e x * v e) * (q e y * w e) := by
    rw [map_mul, Pi.mul_apply, mul_mul_mul_comm]
  rw [hd, hm, real_div, real_mul (q e x * v e)]
  simp only [feature, ContinuousMap.smul_apply, smul_eq_mul, realTest, ContinuousMap.coe_mk]
  rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), ← sq, Real.sq_sqrt (hA e)]
  ring

theorem phase_pair (q : E → Charge I) (hA : ∀ e, 0 ≤ A e)
    (v w : E → Circle) :
    ReflectionKernel.integral (product I) 2 (feature q A v) (feature q A w) 1 1 =
      partition q A (v/w) * partition q A (v*w) := by
  let H (z : (I → Circle) × (I → Circle)) :=
    angleWeight q A (v/w) z.1 * angleWeight q A (v*w) z.2
  have hc : Continuous H := ((continuous_angleWeight _ _ _).comp continuous_fst).mul
    ((continuous_angleWeight _ _ _).comp continuous_snd)
  have he (x y : I → Circle) : H (x/y, x*y) =
      Real.exp (2 * ∑ e, feature q A v e x * feature q A w e y) := by
    dsimp only [H, angleWeight]
    rw [← Real.exp_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun e _ => phase_entry q hA v w x y e)
  have hi := integral_doubleAngles hc
  simp only [he] at hi
  simp only [ReflectionKernel.integral, ContinuousMap.one_apply, one_mul]
  exact hi.trans (by simp only [H, integral_const_mul, integral_mul_const, partition])

theorem opposite (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (v w : E → Circle) :
    (partition q A v * partition q A w)^2 ≤
      (partition q A 1)^2 * (partition q A (w*v) * partition q A (w/v)) := by
  choose u hu using fun e => exists_square_root ((w/v) e)
  have hu' : u*u = w/v := funext hu
  have hv : (v*u)/u = v := mul_div_cancel_right _ _
  have hw : (v*u)*u = w := by rw [mul_assoc, hu', mul_div_cancel]
  have hm : (v*u)*(v*u) = w*v := by rw [← hw]; ac_rfl
  have h := cross_le (product I) (feature q A (v*u)) (feature q A u)
  rw [phase_pair q hA, phase_pair q hA, phase_pair q hA,
    hv, hw, hm, hu', div_self', div_self'] at h
  exact h.trans_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
