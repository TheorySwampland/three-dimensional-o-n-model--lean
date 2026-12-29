module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Affine
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-! Affine change of variables for the three-dimensional window and for an ordered pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory MeasureTheory.Measure QFTInfra.Foundation
open scoped Topology

private theorem integral_translate_smul {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) [IsAddHaarMeasure μ] (r : ℝ) (hr : 0 < r)
    (v : X) (A : X → E) :
    (∫ y, A y ∂μ) = r ^ Module.finrank ℝ X • ∫ x, A (v + r • x) ∂μ := by
  let B (x : X) := A (v + x)
  change (∫ y, A y ∂μ) = r ^ Module.finrank ℝ X • ∫ x, B (r • x) ∂μ
  rw [integral_comp_smul_of_nonneg μ B r (hR := hr.le), smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]
  exact (integral_add_left_eq_self (μ := μ) A v).symm

private theorem finrank_point : Module.finrank ℝ (Point 2) = 3 := by
  simp only [Point, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem affineTest_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Δ : ℝ) {a b : ℝ} (hab : 0 < a + b) (f : RealTest) (A : Point 2 → E) :
    (∫ y, affineTest Δ hab f y • A y) =
      ∫ x, (((a + b) / 2) ^ Δ * f x) • A (affine a b hab x) := by
  let r := (a + b) / 2
  have hr : 0 < r := half_pos hab
  have hpow : r ^ (3 : ℕ) * r ^ (Δ - 3) = r ^ Δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring
  calc
    _ = r ^ (3 : ℕ) • ∫ x, affineTest Δ hab f (affine a b hab x) • A (affine a b hab x) := by
      simpa only [finrank_point,affine_apply] using
        integral_translate_smul volume r hr (Pi.single 0 ((b - a) / 2))
          (fun y => affineTest Δ hab f y • A y)
    _ = _ := by
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp only
      rw [affineTest_apply, Homeomorph.symm_apply_apply, smul_smul, ← mul_assoc]
      change (r ^ (3 : ℕ) * r ^ (Δ - 3) * f x) • _ = (r ^ Δ * f x) • _
      rw [hpow]

theorem affine_integral_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : 0 < a + b) (A : Point 2 × Point 2 → E) :
    (∫ y, A y) = ((a + b) / 2) ^ (6 : ℕ) •
      ∫ x : Point 2 × Point 2, A (affine a b hab x.1, affine a b hab x.2) := by
  let : (volume : Measure (Point 2 × Point 2)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2)) volume
  let c : Point 2 := Pi.single 0 ((b - a) / 2)
  have he := integral_translate_smul volume ((a + b) / 2) (half_pos hab) (c,c) A
  rw [Module.finrank_prod, finrank_point] at he
  refine he.trans (congrArg (fun z : E => ((a + b) / 2) ^ (6 : ℕ) • z) ?_)
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [affine_apply hab x.1, affine_apply hab x.2]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
