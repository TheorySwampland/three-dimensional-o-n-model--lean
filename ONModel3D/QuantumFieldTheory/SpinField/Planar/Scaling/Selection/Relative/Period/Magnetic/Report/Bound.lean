module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Series
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the coefficient of a whole Fourier term complex until
the final multiplication. The local measures stay real. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Packing (Grid gap nearest nearest_le nearest_le_one grid_lower)

variable {κ : Type} {F : Frame κ} {m : ℕ}
open Flow.Slot (Mass)
open Packing (chargeSet)
open Finset

variable {s : Finset (Grid m)} {u v t C α : ℝ} {n : ℕ}

theorem paired_product (L : Placement.Layout F u v n) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (ht : 0 ≤ t)
    (a : ℂ) (z : Fin n → ℂ) {x y : Fin n → Mass F u} {w : Fin n → ℝ}
    (hp : ∀ i, Paired t (w i) (x i) (y i)) :
    Paired t (‖a‖ * Real.exp η.val *
      ∏ i, 2 * (‖z i‖ * w i * (L.scale i).val^(-Placement.loss F η.val)))
      ((a * ∏ i, z i).re • L.product η hA hu x)
      ((a * ∏ i, z i).re • L.product η hA hu y) := by
  have hz : ‖(a * ∏ i, z i).re‖ ≤ ‖a‖ * ∏ i, ‖z i‖ := by
    rw [Real.norm_eq_abs,← norm_prod,← norm_mul]
    exact Complex.abs_re_le_norm _
  have hpos := prod_nonneg (s := univ)
    (fun i _ => mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hp i).nonneg)
  refine ((Paired.multiple ht (L.product η hA hu) hp).smul _).mono ht ?_
  refine (mul_le_mul hz (mul_le_mul_of_nonneg_right (L.norm_product_le η hA hu) hpos)
    (mul_nonneg (norm_nonneg _) hpos) ((norm_nonneg _).trans hz)).trans_eq ?_
  simp only [Placement.Layout.cost,prod_mul_distrib]
  ring

theorem chargeSet_pos (hC : 0 < C) (s : Finset (Grid m)) : 0 < chargeSet C α s :=
  prod_pos fun i _ => charge_pos s i hC

theorem charge_double (C α : ℝ) (s : Finset (Grid m)) (i : Grid m) :
    charge (2*C) α s i = 2 * charge C α s i := by unfold charge; ring

theorem charge_stack {v w : Fin s.card → ℝ} (h₀ : ∀ i, 0 ≤ w i)
    (hw : ∀ i, w i ≤ v i * charge C α s (site s i)) :
    ∏ i, 2 * w i ≤ (∏ i, v i) * chargeSet (2*C) α s := by
  have he : chargeSet (2*C) α s = ∏ i, charge (2*C) α s (site s i) :=
    (prod_site s (charge _ _ s)).symm
  rw [he,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (by norm_num) (h₀ i)) fun i _ => ?_
  rw [charge_double,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hw _) (by norm_num)

theorem paired_stack (L : Placement.Layout F u v s.card) (η : Wide)
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (ht : 0 ≤ t)
    (a : ℂ) (z : Fin s.card → ℂ) {x y : Fin s.card → Mass F u} {w e : Fin s.card → ℝ}
    (hp : ∀ i, Paired t (w i) (x i) (y i))
    (hw : ∀ i, ‖z i‖ * w i * (L.scale i).val^(-Placement.loss F η.val) ≤
      e i * charge C α s (site s i)) :
    Paired t (‖a‖ * Real.exp η.val * ((∏ i, e i) * chargeSet (2*C) α s))
      ((a * ∏ i, z i).re • L.product η hA hu x)
      ((a * ∏ i, z i).re • L.product η hA hu y) := by
  refine (paired_product L η hA hu ht a z hp).mono ht (mul_le_mul_of_nonneg_left
    (charge_stack (fun i => ?_) hw) (by positivity))
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (hp i).nonneg)
    (Real.rpow_pos_of_pos (L.scale i).property _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
