module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Band.Cube
import Mathlib.Tactic.FinCases

/-! Place one oriented offset and its positive bond in both the
small cube and its comparison chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram

open PhaseDiagram.Pressure (box_mem_iff)
open XY.Current (internalBonds mem_internal)

def offset (j : Fin 2) (t u v : ℤ) : Site :=
  if j = 0 then ![t,u,v] else ![t,v,u]

theorem offset_time (j : Fin 2) (t u v : ℤ) : offset j t u v 0 = t := by
  fin_cases j <;> rfl

theorem offset_normal (j : Fin 2) (t u v : ℤ) : offset j t u v j.succ = u := by
  fin_cases j <;> rfl

theorem offset_tangent (j : Fin 2) (t u v : ℤ) : offset j t u v (other j).succ = v := by
  fin_cases j <;> rfl

theorem offset_mem (j : Fin 2) {r : ℕ} {t u v : ℤ} (ht : Within r t)
    (hu : Within r u) (hv : Within r v) : offset j t u v ∈ box r := by
  refine (box_mem_iff ..).mpr fun a => ?_
  rcases axis_cases j a with rfl|rfl|rfl
  · rw [offset_time]
    exact ht
  · rw [offset_normal]
    exact hu
  rw [offset_tangent]
  exact hv

theorem offset_bond {r : ℕ} (hr : 1 ≤ r) {x : Site} (hx : x ∈ box r) (d : Fin 3) :
    (x,d) ∈ internalBonds (box (4*r)) ∧ (x,d) ∈ internalBonds (box (r+1)) := by
  have h : (x,d) ∈ internalBonds (box (r+1)) :=
    mem_internal.mpr ⟨PhaseDiagram.Pressure.box_succ _ hx,(neighbor hx d).1⟩
  exact ⟨XY.Current.internal_mono (Stress.Fixed.Construction.WallGate.Angle.box_le_box (by omega)) h,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
