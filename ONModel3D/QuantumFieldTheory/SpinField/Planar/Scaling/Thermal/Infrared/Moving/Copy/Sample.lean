module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! A compact positive dipole is a finite sum of real angular tests
with nonnegative sampling weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy

open Critical Collision MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (DoubleAngle)
open Dose.Neutral.Replica (Square)
open scoped ComplexConjugate

variable {S : LatticeFamily} {H : Dipole}

private theorem sample_cosines (hS : IsRawField S) (z : UnitFn) (a : Spacing) (H : Dipole)
    (U V : Finset Site)
    (hU : ∀ x ∉ U, H.1 (OrderedPhase.samplePoint (inverseMesh a) x) = 0)
    (hV : ∀ x ∉ V, H.2 (OrderedPhase.samplePoint (inverseMesh a) x) = 0) :
    let u := fun x => a.val^3 * (z a).val * H.1 (OrderedPhase.samplePoint (inverseMesh a) x)
    let v := fun y => a.val^3 * (z a).val * H.2 (OrderedPhase.samplePoint (inverseMesh a) y)
    sample hS z a H = ∑ x ∈ U, ∑ y ∈ V, (u x * v y) •
      Response.observable (Lattice.test (XY.evaluation x / XY.evaluation y)) := by
  intro u v
  ext σ
  have hu := congrArg (fun A : Removal.Test => A σ) (Removal.sample_sum hS z a H.1 U hU)
  have hv := congrArg (fun A : Removal.Test => A σ) (Removal.sample_sum hS z a H.2 V hV)
  simp only [Removal.sample, Removal.spin, ContinuousMap.coe_mk, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, Complex.real_smul] at hu hv
  change magnetic ((z a).val • S a σ) H.1 =
    ∑ x ∈ U, ((u x : ℝ) : ℂ) * (XY.point (σ x) : ℂ) at hu
  change magnetic ((z a).val • S a σ) H.2 =
    ∑ y ∈ V, ((v y : ℝ) : ℂ) * (XY.point (σ y) : ℂ) at hv
  simp only [sample, ContinuousMap.coe_mk, Dipole.read, hu, hv]
  rw [map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← mul_assoc,
    mul_right_comm ((u x : ℝ) : ℂ), mul_assoc, ← Circle.coe_mul, ← Complex.ofReal_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Response.observable, ContinuousMap.comp_apply, Lattice.test_apply, XY.re]
  rfl

theorem sign_sample {β : ℝ} (hβ : 0 ≤ β) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (hH : H.Admissible) {B : DoubleAngle} (hB : Square B) :
    pair (XY.freeState β) (sample hS z a H) B ≤ 0 := by
  obtain ⟨U,hU⟩ := OrderedPhase.exists_sample_box (inverseMesh a) H.1 hH.1.1
  obtain ⟨V,hV⟩ := OrderedPhase.exists_sample_box (inverseMesh a) H.2 hH.2.1
  rw [sample_cosines hS z a H _ _ hU hV]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]
  refine Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le)
      (hH.1.2 _)) (mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le)
      (hH.2.2 _))) (sign_test hβ _ hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy
