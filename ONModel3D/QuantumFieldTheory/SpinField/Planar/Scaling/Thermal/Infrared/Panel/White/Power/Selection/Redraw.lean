module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Thinning
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-! Exchange the unused exit at one block with a fresh draw of the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory

open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

private def swapIndex (b : ↥(t.B U)) : Equiv.Perm (t.Stops U × t.StopIndex) where
  toFun p := (Function.update p.1 b p.2,p.1 b)
  invFun p := (Function.update p.1 b p.2,p.1 b)
  left_inv := by rintro ⟨z,j⟩; simp
  right_inv := by rintro ⟨z,j⟩; simp

private theorem point (z : t.Stops U) :
    (t.exits U).real {z} = ∏ b, t.firstExit.toMeasure.real {z b} := by
  simp only [Measure.real,exits,Measure.pi_singleton,ENNReal.toReal_prod]

private theorem swap_cost (b : ↥(t.B U)) (z : t.Stops U) (j : t.StopIndex) :
    (t.exits U).real {Function.update z b j} * t.firstExit.toMeasure.real {z b} =
      (t.exits U).real {z} * t.firstExit.toMeasure.real {j} := by
  rw [t.point,t.point,← mul_prod_erase _ _ (mem_univ b),← mul_prod_erase _ (fun i =>
    t.firstExit.toMeasure.real {z i}) (mem_univ b),Function.update_self]
  have he : (∏ i ∈ univ.erase b, t.firstExit.toMeasure.real {Function.update z b j i}) =
      ∏ i ∈ univ.erase b, t.firstExit.toMeasure.real {z i} := by
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [he]
  ring

theorem redraw_exit (b : ↥(t.B U)) (F : t.Stops U → ℝ) :
    (∫ z, ∫ j, F (Function.update z b j) ∂t.firstExit.toMeasure ∂t.exits U) =
      ∫ z, F z ∂t.exits U := by
  let H (p : t.Stops U × t.StopIndex) :=
    (t.exits U).real {p.1} * (t.firstExit.toMeasure.real {p.2} * F p.1)
  have h := Equiv.sum_comp (t.swapIndex b) H
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := H)] at h
  have he (z : t.Stops U) (j : t.StopIndex) :
      H (t.swapIndex b (z,j)) = (t.exits U).real {z} *
        (t.firstExit.toMeasure.real {j} * F (Function.update z b j)) := by
    change (t.exits U).real {Function.update z b j} *
      (t.firstExit.toMeasure.real {z b} * F (Function.update z b j)) = _
    rw [← mul_assoc,t.swap_cost,mul_assoc]
  simp_rw [he,← mul_sum] at h
  have hc (z : t.Stops U) : (∑ j, H (z,j)) = (t.exits U).real {z} * F z := by
    have h0 : (∫ _ : t.StopIndex, F z ∂t.firstExit.toMeasure) = F z := by simp
    rw [integral_fintype .of_finite] at h0
    simp only [smul_eq_mul] at h0
    simp only [H,← mul_sum,h0]
  simp_rw [hc] at h
  simp only [integral_fintype .of_finite,smul_eq_mul]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
