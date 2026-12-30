module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Vacuum.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Vacuum.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Forecast
import Mathlib.Tactic.Ring

/-! The approximating sum of products before and after passing to the thermal ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Scaling.Equator.Contact.Outer.Multiply
open Recovery.Plane.Hole (Reading)
open Law (root)
open NonGaussian (betaChi)
open scoped Topology

export Recovery.Plane.Arm.Collar (vector_bound posterior)

variable (β : ℕ → Length.Band)

/-- The finite sum of products applied to the root, before the limit. -/
def approximant {I : Type} [Fintype I] (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)
    (u s : I → ℕ → Reading) (C : ℝ) : Light.Ultra.sections Light.Wave.Layer :=
  (C : ℂ) • ∑ j, Light.Ultra.act (Reading.multiplier (u j))
    (Light.Ultra.act (Reading.multiplier (s j)) (root β a X Y hd))

theorem approximant_apply {I : Type} [Fintype I] (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)
    (u s : I → ℕ → Reading) (C : ℝ) (p : Index) (w : Law.Words p) :
    ((approximant β a X Y hd u s C).val p).ofLp w =
      ((C * (∑ j, (u j p.1).wave p w * (s j p.1).wave p w) * √(Law.reference β a X Y p w) : ℝ) : ℂ) := by
  have h (j : I) : ((Light.Ultra.act (Reading.multiplier (u j))
      (Light.Ultra.act (Reading.multiplier (s j)) (root β a X Y hd))).val p).ofLp w =
      (((u j p.1).wave p w * (s j p.1).wave p w * √(Law.reference β a X Y p w) : ℝ) : ℂ) := by
    change (Law.row (fun p => (u j p.1).wave p) p (Law.row (fun p => (s j p.1).wave p) p
      ((root β a X Y hd).val p))).ofLp w = _
    rw [Law.row_apply,Law.row_apply,Law.root_apply]
    push_cast
    ring
  have hsum : ((∑ j, Light.Ultra.act (Reading.multiplier (u j))
      (Light.Ultra.act (Reading.multiplier (s j)) (root β a X Y hd))).val p).ofLp w =
      ∑ j, ((Light.Ultra.act (Reading.multiplier (u j))
        (Light.Ultra.act (Reading.multiplier (s j)) (root β a X Y hd))).val p).ofLp w := by
    rw [Submodule.coe_sum,Finset.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  change (C : ℂ) * (((∑ j, Light.Ultra.act (Reading.multiplier (u j))
      (Light.Ultra.act (Reading.multiplier (s j)) (root β a X Y hd))).val p).ofLp w) = _
  rw [hsum]
  simp only [h]
  rw [← Complex.ofReal_sum,← Complex.ofReal_mul,← Finset.sum_mul,mul_assoc]

theorem vector_approximant {I : Type} [Fintype I] (V : Ultrafilter Index) (a : ℕ → Spacing)
    (X Y : Set ℂ) (hd : Disjoint X Y) (u s : I → ℕ → Reading) (C : ℝ) :
    Light.Ultra.vector V (approximant β a X Y hd u s C) =
      (C : ℂ) • ∑ j, Magnetic.op V (u j) (Magnetic.op V (s j) (Light.Ultra.vector V (root β a X Y hd))) := by
  rw [approximant,map_smul,map_sum]
  simp only [Magnetic.op,Light.Ultra.operator_vector]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
end
