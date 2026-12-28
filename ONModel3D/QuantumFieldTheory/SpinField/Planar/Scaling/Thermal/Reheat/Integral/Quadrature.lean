module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import Mathlib.MeasureTheory.Integral.Prod

/-! Exchange the cell integral with the thermal state at fixed
positive spacing. No condition on the relative supports of the tests
is used on the original row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open FirstZero.Ball (RealWord)
open Length (Band)

variable {S : LatticeFamily} {a : Spacing} {n : ℕ}

theorem expectation (β : Band) (a z : Spacing) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) (x : Config 2 n) :
    z.val ^ n * (∫ σ, tensor a l f σ x ∂(XY.freeState β).toMeasure) =
      sample β a z l x * tests a f x := by
  have he (σ : SpinConfiguration 2) : tensor a l f σ x =
      tests a f x * ∏ i, (σ (Collision.cell a (x i))).val (l i) := by
    simp only [tensor,leg,tests,Finset.prod_mul_distrib]
  simp only [he,integral_const_mul,sample,spinMoment,Function.comp_apply]
  ring

theorem row (hS : IsRawField S) (β : Band) (ha : a.val ≤ 1)
    (z : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    Integrable (fun x => sample β a z l x * tests a f x) ∧
      RealWord (law (XY.freeState β) S (fun _ => z) a) l f =
        ∫ x, sample β a z l x * tests a f x := by
  have ht := tensor_integrable (XY.freeState β) ha l f
  constructor
  · exact (ht.integral_prod_right.const_mul (z.val ^ n)).congr
      (Eventually.of_forall (expectation β a z l f))
  rw [RealWord,law,(lattice_scaled hS (fun _ => z)).mixedMoment_map]
  change (∫ σ, ∏ i, (z.val • S a σ) (componentTest (l i) (f i)) ∂(XY.freeState β).toMeasure) = _
  simp only [tensor_integral hS ha,integral_const_mul]
  rw [integral_integral_swap ht,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (expectation β a z l f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
