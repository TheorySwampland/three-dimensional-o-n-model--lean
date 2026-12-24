module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power

/-! The Fourier integrals of the circle system without normalization increase
in every coupling, uniform-phase-diagram/arm/lift.md, lines 95–98. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MeasureTheory PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] {A B : E → ℝ}

/-- The partition function increases, since its tangent has nonnegative slope. -/
theorem partition_mono (q : E → XY.Charge I) (hA : ∀ e, 0 ≤ A e) (h : ∀ e, A e ≤ B e) :
    XY.partition q A 1 ≤ XY.partition q B 1 := by
  have hi (f : (I → Circle) → ℝ) (hf : Continuous f) : Integrable f (XY.product I) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr (e : E) : Continuous fun x => XY.re (q e x) :=
    XY.continuous_re.comp (map_continuous (q e))
  have hw := XY.continuous_angleWeight q A 1
  have h1 (x : I → Circle) : XY.angleWeight q A 1 x + ∑ e, (B e - A e) *
      (XY.re (q e x) * XY.angleWeight q A 1 x) ≤ XY.angleWeight q B 1 x := by
    have he : XY.angleWeight q B 1 x = XY.angleWeight q A 1 x *
        Real.exp (∑ e, (B e - A e) * XY.re (q e x)) := by
      rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
      rw [Pi.one_apply, mul_one]
      ring
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
      (∑ e, (B e - A e) * XY.re (q e x))) (Real.exp_pos (∑ e, A e * XY.re (q e x * 1))).le
    rw [he]
    refine le_trans (le_of_eq ?_) h2
    change XY.angleWeight q A 1 x + _ = XY.angleWeight q A 1 x * _
    rw [mul_add, mul_one, add_comm, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun e _ => by ring)
  have hs : Continuous fun x => ∑ e, (B e - A e) * (XY.re (q e x) * XY.angleWeight q A 1 x) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul ((hr e).mul hw)
  have h2 := integral_mono (hi _ (hw.add hs)) (hi _ (XY.continuous_angleWeight q B 1)) h1
  have h3 : ∫ x, (XY.angleWeight q A 1 x + ∑ e, (B e - A e) *
      (XY.re (q e x) * XY.angleWeight q A 1 x)) ∂XY.product I =
        XY.partition q A 1 + ∑ e, (B e - A e) * XY.coefficient q A (q e) := by
    rw [integral_add (hi _ hw) (hi _ hs), integral_finsetSum _ fun e _ =>
      hi (fun x => (B e - A e) * (XY.re (q e x) * XY.angleWeight q A 1 x))
        (continuous_const.mul ((hr e).mul hw))]
    simp only [integral_const_mul]
    rfl
  refine le_trans (le_add_of_nonneg_right ?_) (h3.symm.trans_le h2)
  exact Finset.sum_nonneg fun e _ =>
    mul_nonneg (sub_nonneg.mpr (h e)) (XY.coefficient_nonneg q hA (q e))

theorem coefficient_mono (q : E → XY.Charge I) (hA : ∀ e, 0 ≤ A e) (h : ∀ e, A e ≤ B e)
    (p : XY.Charge I) : XY.coefficient q A p ≤ XY.coefficient q B p := by
  have hB (e : E) : 0 ≤ B e := (hA e).trans (h e)
  have h1 : XY.fourier q A p ≤ XY.fourier q B p := by
    rw [XY.fourier_eq, XY.fourier_eq]
    exact XY.comparison q hA h 1 p 1
  have h2 (C : E → ℝ) : XY.coefficient q C p = XY.fourier q C p * XY.partition q C 1 :=
    (div_mul_cancel₀ _ (XY.partition_pos _ _ _).ne').symm
  rw [h2, h2]
  exact mul_le_mul h1 (partition_mono q hA h) (XY.partition_pos _ _ _).le
    (XY.fourier_nonneg q hB p)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
