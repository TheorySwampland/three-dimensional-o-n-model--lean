module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.Linarith

/-! # Lattice vectors close to a given vector of the frame -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift

open UniqueCFT.Entropy.Sweep
open Plane (place)

theorem spot_add (ω : Circle × ℂ) (x u : Site) :
    spot ω (x + u) - spot ω x = rotation ω.1 (embed ![u 1,u 2]) := by
  have h : (![(x + u) 1,(x + u) 2] : UniqueCFT.Entropy.Sweep.Site) = ![u 1,u 2] + ![x 1,x 2] := by
    ext k
    fin_cases k
    · exact add_comm _ _
    exact add_comm _ _
  rw [spot,spot,h,position,position,map_add,map_add,map_add,map_add]
  ring

/-- The planar lattice contains a vector at distance at most one. -/
theorem lattice_near (ω : Circle × ℂ) (z : ℂ) :
    ∃ u : Site, u 0 = 0 ∧ ∀ x, ‖spot ω (x + u) - spot ω x - z‖ ≤ 1 := by
  let v := (rotation ω.1).symm z
  refine ⟨place ![round v.re,round v.im],rfl,fun x => ?_⟩
  have hz : z = rotation ω.1 v := ((rotation ω.1).apply_symm_apply z).symm
  rw [spot_add,hz,← map_sub,LinearIsometryEquiv.norm_map]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₁ := abs_sub_round v.re
  have h₂ := abs_sub_round v.im
  rw [abs_sub_comm] at h₁ h₂
  rw [Complex.sub_re,Complex.sub_im,embed_re,embed_im]
  change |((round v.re : ℤ) : ℝ) - v.re| + |((round v.im : ℤ) : ℝ) - v.im| ≤ 1
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift
