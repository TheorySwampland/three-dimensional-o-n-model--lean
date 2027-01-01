module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line.Pole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Every nonzero normal lying in the time-zero plane can be normalized to a complex direction. A transverse orthogonal frame factors into at most two such reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse

open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (axis)
open Stress (Tensor reflection)
open Stress.Geometry (radius_sq radius_pos reflection_apply reflection_orthogonal reflection_symm)
open Stress.WardFlux.Chart (axis_reflection axis_ne reflection_scale)
open Matrix

variable {A B : Tensor} {x y : Point 2}

open Planar.Recovery.Plane.Footprint (planeLift)

theorem normal (hx : x 0 = 0) (hne : x ≠ 0) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ reflection x = Line.matrix n := by
  let z : ℂ := ⟨x 1,x 2⟩
  have hv : planeLift z = x := by
    ext i
    fin_cases i
    · exact hx.symm
    · rfl
    rfl
  have hz : z ≠ 0 := fun h => hne (by
    rw [← hv,h]
    ext i
    fin_cases i <;> simp [planeLift])
  have hp := norm_pos_iff.mpr hz
  have hs : planeLift (‖z‖⁻¹ • z) = ‖z‖⁻¹ • x := by
    rw [← hv]
    ext i
    fin_cases i <;> simp [planeLift]
  refine ⟨‖z‖⁻¹ • z,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  rw [Line.matrix,hs,reflection_scale (inv_pos.mpr hp).ne']

theorem reduce (hB : Bᵀ*B = 1) (h₀ : B *ᵥ axis 0 = axis 0) (h₁ : B *ᵥ axis 1 ≠ axis 1) :
    ∃ n : ℂ, ‖n‖ = 1 ∧
      (Line.matrix n * B) *ᵥ axis 0 = axis 0 ∧ (Line.matrix n * B) *ᵥ axis 1 = axis 1 := by
  let y : Point 2 := B *ᵥ axis 1
  have hh : (y - axis (d := 2) 1) 0 = 0 := by
    change (B *ᵥ axis 1) 0 - axis (d := 2) 1 0 = 0
    rw [component hB h₀ _,sub_self]
  obtain ⟨n,hn,he⟩ := normal hh (sub_ne_zero.mpr h₁)
  refine ⟨n,hn,?_,?_⟩
  · rw [← he,← mulVec_mulVec,h₀,reflection_apply]
    have hz : (y-axis (d := 2) 1) ⬝ᵥ axis 0 = 0 := by simpa [axis] using hh
    rw [hz,mul_zero,zero_smul,sub_zero]
  rw [← he,← mulVec_mulVec]
  exact exchange (pairing hB _ _) h₁

theorem second : ∃ n : ℂ, ‖n‖ = 1 ∧ reflection (axis 2) = Line.matrix n :=
  normal (by simp [axis]) (axis_ne 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Transverse
end
