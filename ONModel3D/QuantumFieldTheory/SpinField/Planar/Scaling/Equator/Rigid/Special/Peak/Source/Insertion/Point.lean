module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Definition
public import Mathlib.MeasureTheory.Integral.Prod
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity

/-! The lattice point sensor is a measurable function of its
position and spin configuration. Its norm is bounded by the
inverse of the actual magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical Stress.Fixed
open Equator.Quiet.Profile (amp amp_pos)
open Equator.Quiet.Profile.Insertion (kernel)
open Equator.Quiet.Sphere (flatMass flatMass_pos smooth_flatWeight flatWeight_integrable
  flatWeight_nonneg)
open Selection.Speed (spacing)

variable {F : Frame} {ρ : ℝ}

theorem kernel_nonneg (hρ : 0 < ρ) (x : Point 2) : 0 ≤ kernel ρ x := by
  have hm := flatMass_pos (s := 0) ⟨le_rfl, zero_le_one⟩
  exact mul_nonneg (by positivity) (flatWeight_nonneg 0 le_rfl _)

theorem kernel_measurable (ρ : ℝ) : Measurable (kernel ρ) :=
  measurable_const.mul ((smooth_flatWeight 0 le_rfl).continuous.measurable.comp
    (measurable_id.const_smul ρ⁻¹))

theorem kernel_integrable (hρ : 0 < ρ) : Integrable (kernel ρ) :=
  ((integrable_comp_smul_iff volume _ (inv_pos.mpr hρ).ne').mpr
    (flatWeight_integrable 0 ⟨le_rfl, zero_le_one⟩)).const_mul _

theorem kernel_unit (hρ : 0 < ρ) : (∫ x, kernel ρ x) = 1 := by
  have hm := flatMass_pos (s := 0) ⟨le_rfl, zero_le_one⟩
  unfold kernel
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hρ.le,
    show Module.finrank ℝ (Point 2) = 3 by simp [Point], smul_eq_mul]
  exact inv_mul_cancel₀ (mul_pos (pow_pos hρ 3) hm).ne'

theorem point_measurable (F : Frame) : Measurable (Function.uncurry F.point) := by
  let X := Point 2 × SpinConfiguration 2
  let p (a : X × Point 2) := Collision.cell (spacing F.t) (a.1.1 - a.2)
  have hp : Measurable p := (Collision.measurable_cell (spacing F.t)).comp
    ((measurable_fst.comp measurable_fst).sub measurable_snd)
  have hm : Measurable (fun a : SpinConfiguration 2 × Site => (a.1 a.2).val 0) :=
    measurable_from_prod_countable_left fun i => (coordinate_bounded i 0).1
  have hh : Measurable (fun a : X × Point 2 =>
      kernel F.ρ a.2 * ((a.1.2 (p a)).val 0 / amp F.ν F.t)) :=
    ((kernel_measurable F.ρ).comp measurable_snd).mul
      ((hm.comp ((measurable_snd.comp measurable_fst).prodMk hp)).div_const _)
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem point_le (hρ : 0 < F.ρ) (x : Point 2) (σ : SpinConfiguration 2) :
    |F.point x σ| ≤ (amp F.ν F.t)⁻¹ := by
  let f (y : Point 2) := kernel F.ρ y * (amp F.ν F.t)⁻¹
  have hf : Integrable f := (kernel_integrable hρ).mul_const _
  have he : (∫ y, f y) = (amp F.ν F.t)⁻¹ := by
    unfold f
    rw [integral_mul_const, kernel_unit hρ, one_mul]
  rw [← Real.norm_eq_abs, ← he, Frame.point]
  apply norm_integral_le_of_norm_le hf
  filter_upwards with y
  have hc : ‖(σ (Collision.cell (spacing F.t) (x - y))).val 0‖ ≤ 1 :=
    (PiLp.norm_apply_le _ 0).trans_eq (norm_eq_of_mem_sphere _)
  rw [norm_mul, norm_div, Real.norm_of_nonneg (kernel_nonneg hρ y),
    Real.norm_of_nonneg (amp_pos _ _).le]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hc (amp_pos _ _).le).trans_eq (one_div _)) (kernel_nonneg hρ y)

theorem point_bounded (hρ : 0 < F.ρ) (x : Point 2) : IsBoundedObservable (F.point x) :=
  ⟨Measurable.of_uncurry_left (f := F.point) (x := x) (point_measurable F),
    _, point_le hρ x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
