module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Disk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A singleton letter carries a uniform graph price and a conformal
weight proportional to the reciprocal cell width to the real exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

def one (r : ℝ) (i : Fin 2) (y : Point 2) :=
  legs (n := 1) (fun _ => i) (fun _ => y) (fun _ => tick M r)

theorem measurable_one (r : ℝ) (i : Fin 2) : Measurable (one M r i) := by
  have h : Measurable (fun y : Point 2 => (⟨fun _ : Fin 1 => embed y,
      fun _ => embed_norm _⟩ : Graph.Poles 1)) := by
    exact Measurable.subtype_mk (measurable_pi_iff.mpr fun _ => Atlas.embed_continuous.measurable)
  exact (Graph.measurable_assemble 1).comp (measurable_const.prodMk h)

def unit_price := exp M.loss * (M.cost * exp M.loss) * factor M

theorem unit_price_pos : 0 < unit_price M :=
  mul_pos (mul_pos (Real.exp_pos _) (mul_pos M.cost_pos (Real.exp_pos _))) (factor_pos M)

structure Admissible (M : Model F) (r δ : ℝ) : Prop where
  pos : 0 < r
  upper : 4*r ≤ 1
  paid : shift M ≤ 1/4
  nonneg : 0 ≤ δ
  bounded : δ ≤ 1

variable {M} (h : Admissible M r δ)
namespace Admissible

include h

theorem upper' : r ≤ 1 := by linarith only [h.pos,h.upper]

theorem price (i : Fin 2) (x : Point 2) : M.price r (one M r i x) ≤ unit_price M := by
  have hh := price_bound M (n := 1) (fun _ => i) (fun _ => x) (fun _ => tick M r)
    h.pos h.upper' (fun _ => tick_le M h.pos)
  rw [pow_one,Fintype.prod_unique] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_
    (mul_pos (Real.exp_pos _) (mul_pos M.cost_pos (Real.exp_pos _))).le)
  have hx : r/(tick M r).val ≤ factor M := (div_le_iff₀ (tick M r).property).mpr
    (factor_bound M h.pos)
  refine (Real.rpow_le_rpow (div_nonneg h.pos.le (tick M r).property.le) hx (shift_pos M).le).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le (factor_one M)
    (by linarith only [h.paid] : shift M ≤ 1)).trans_eq (Real.rpow_one _)

theorem scale (x : Point 2) :
    conversion δ (tick M r) x ≤ factor M * (r⁻¹)^δ := by
  have ht := (tick M r).property
  have hr := h.pos
  have he : (tick M r).val⁻¹ ≤ factor M * r⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hr,inv_mul_le_iff₀ ht,mul_comm]
    exact factor_bound M h.pos
  refine (conversion_le x (tick M r) h.nonneg).trans <|
    (Real.rpow_le_rpow (inv_pos.mpr ht).le he h.nonneg).trans ?_
  rw [Real.mul_rpow (factor_pos M).le (inv_pos.mpr hr).le]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (factor_one M)
    h.bounded).trans_eq (Real.rpow_one _)) (by positivity)

end Admissible

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
