module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.PSeries

/-! # Quantitative rotation frames from the strictly summable axial power -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology
open Threshold
open Rotation.Cone.Pinch (Rows rowSum)

variable {ν : Grid.Law}

/-- Strict relative magnetic decay sums the full longitudinal row
at any lattice spacing. No asymptotic ratio at a fixed dilation is
needed. -/
theorem rows (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : ℝ, 0 < B ∧ Rows ν B := by
  obtain ⟨η,c,_,hη,_,hc,_,hp⟩ := (Current.Twist.contact_bounds hν).growth
  let f := fun j : ℕ => ((j+1:ℕ):ℝ)^(-(1+η))
  have hf : Summable f := (summable_nat_add_iff 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith only [hη] : -(1+η) < -1))
  have hn (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  have ht : 0 < ∑' j, f j := hf.tsum_pos hn 0 (by unfold f; positivity)
  have hC := pointDecayConstant_pos
  refine ⟨(∑' j, f j) * (pointDecayConstant / c),by positivity,?_⟩
  intro s hs n
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hbound (j : ℕ) : axial ν ((j+1)*s) ≤ f j * (pointDecayConstant / c * boxDensity ν s) := by
    have ha := (hp s ((j+1)*s) hs (Nat.le_mul_of_pos_left s (by omega))).2.2.1
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ hs'.ne'] at ha
    have hb : axial ν s ≤ pointDecayConstant * boxDensity ν s := by
      rw [boxDensity,← mul_div_assoc]
      exact axial_upper hν hs
    rw [show f j = ((j+1:ℕ):ℝ)^(-(1+η)) from rfl,
      Real.rpow_neg (Nat.cast_nonneg _),le_inv_mul_iff₀
      (Real.rpow_pos_of_pos (by positivity) _), div_mul_eq_mul_div,le_div_iff₀ hc,
      mul_comm _ c,← mul_assoc]
    exact ha.trans hb
  rw [rowSum,mul_assoc]
  refine (Finset.sum_le_sum fun j _ => hbound j).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hf.sum_le_tsum _ (fun i _ => hn i))
    (mul_nonneg (by positivity) (boxDensity_pos hν hs).le)

theorem planes (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ Planes ν α := by
  obtain ⟨α,hα,hu,h⟩ := Rotation.Angular.frame_estimate
  obtain ⟨B,hB,hb⟩ := rows hν
  refine ⟨α,hα,hu,?_⟩
  filter_upwards [h (Real.sqrt (2*B)) (by positivity)] with N hN R hR
  have hr := (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ N^200)).trans hR
  obtain ⟨F⟩ := Rotation.Angular.frames hν hB hb (Rotation.Spectrum.hasCut hν hr)
  exact hN R hR ν hν F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end
