module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Flatten
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! In the box susceptibility unit, a uniformly bounded window has
its second moment controlled by the square of its bound in every
free testing graph. This includes differences of two windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxSum_pos)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Signal (variance variance_le_card)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Letter.Bump (unit unit_nonneg)
local notation "Ω" => SpinConfiguration 2

variable {ν π : State} {l : ℕ} {w : Site → ℝ} {W : ℝ} {o : Site}

theorem variance_bound (h : IsFreeBoundaryState betaChi ν) (hw : 0 ≤ W)
    (hb : ∀ x ∈ box l, |w x| ≤ unit ν l 1 * W) : variance ν (box l) w ≤ W^2 := by
  have hd (x : Site) (hx : x ∈ box l) (y : Site) (hy : y ∈ box l) :
      y-x ∈ box (width l) := by
    rw [mem_box_norm,width]
    push_cast
    exact (norm_sub_le _ _).trans
      ((add_le_add (mem_box_norm.mp hy) (mem_box_norm.mp hx)).trans (by linarith))
  refine (variance_le_card h hd (mul_nonneg (unit_nonneg ν l zero_le_one) hw) hb).trans_eq ?_
  have hp := boxSum_pos h (width l)
  have hl : 0 < (width l:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [box_card,show 2*l+1 = width l from rfl,Nat.cast_pow,unit,mul_pow,mul_pow,mul_pow,
    inv_pow,inv_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity)]
  field_simp

theorem second (h : IsFreeBoundaryState betaChi ν)
    (hπ : FreeExterior π (move o (box l))) (hw : 0 ≤ W)
    (hb : ∀ x ∈ box l, |w x| ≤ unit ν l 1 * W) (j : Fin 2) :
    (∫ σ, magnetic (box l) w j (shift o σ) ^ 2 ∂π.toMeasure) ≤ W^2 := by
  refine (moment_shift h hπ w j 1).trans ?_
  simpa using variance_bound h hw hb

theorem first (h : IsFreeBoundaryState betaChi ν)
    (hπ : FreeExterior π (move o (box l))) (hw : 0 ≤ W)
    (hb : ∀ x ∈ box l, |w x| ≤ unit ν l 1 * W) (j : Fin 2) :
    (∫ σ, |magnetic (box l) w j (shift o σ)| ∂π.toMeasure) ≤ W := by
  have hc := ((VectorTest.magnetic (box l) w).continuous j).comp (continuous_shift o)
  have hh := (le_abs_self _).trans
    (pair_bound (π := π) hc.abs (continuous_const (y := (1:ℝ))) hw zero_le_one
      (by simpa only [sq_abs,Function.comp_apply] using second h hπ hw hb j) (by simp))
  simpa only [mul_one,Function.comp_apply] using hh

theorem field_second (h : IsFreeBoundaryState betaChi ν)
    {c i : Site} (hπ : FreeExterior π (move (center c l i) (box l)))
    {f : RealTest} (hw : 0 ≤ W) (hf : ∀ x ∈ box l, |f (point l x)| ≤ W) (j : Fin 2) :
    (∫ σ, field ν c l f j i σ ^ 2 ∂π.toMeasure) ≤ W^2 := by
  refine second h hπ hw (w := window ν l f) ?_ j
  intro x hx
  rw [window,abs_mul,abs_of_nonneg (unit_nonneg ν l zero_le_one)]
  exact mul_le_mul_of_nonneg_left (hf x hx) (unit_nonneg ν l zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
