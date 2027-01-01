module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Project
import Mathlib.Tactic.Ring

/-! Vacuum subtraction at the level of the actual quarter vector.
The response is tested on every exterior self-adjoint element.
A positive-energy coefficient does not see the subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth fee)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}


open UniqueCFT.Modular (Cyclic)

variable {u : Cyclic M Ω} {v : Cyclic M.commutant Ω} {x w z : H}

def center (F : H → ℝ) (Ω x : H) := F x - ‖x‖^2 * F Ω

omit [CompleteSpace H] in
theorem response_center (F : H → ℝ) (Ω x : H) :
    response (center F Ω) Ω x = response F Ω x - F Ω * (⟪Ω,x⟫_ℂ).re := by
  rw [response,response,center,center,norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ)]
  change (_ - _)/4 = _ - _ * RCLike.re (⟪Ω,x⟫_ℂ)
  ring

theorem reads_vacuum (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (Y : Row.self M.commutant) :
    (⟪Ω,Y.val Ω⟫_ℂ).re = (⟪Ω,Row.opposite u v Y⟫_ℂ).re := by
  have h : expect Ω Y.val = ⟪Row.opposite u v Y,Ω⟫_ℂ :=
    Quarter.vacuum_pair v (by rwa [VonNeumannAlgebra.commutant_commutant]) Y.property.1
  rw [expect_apply] at h
  rw [h,← inner_conj_symm (Row.opposite u v Y) Ω,Complex.conj_re]

theorem Actual.centered (h : Actual u v F w) :
    Actual u v (center F Ω) (w - F Ω • Ω) := by
  let I : Row.self M := ⟨1,one_mem _,star_one _⟩
  let L := (LinearMap.range (Row.quarter u v)).topologicalClosure
  have hv : Ω ∈ L := Submodule.le_topologicalClosure _
    (show Ω ∈ LinearMap.range (Row.quarter u v) from ⟨I,Scalar.test_one _ _⟩)
  refine ⟨L.sub_mem h.in_range (L.smul_mem _ hv),fun Y => ?_⟩
  rw [response_center,h.reads,reads_vacuum u v,inner_sub_left,Complex.sub_re,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]

omit [CompleteSpace H] in
theorem center_inner (h : ⟪Ω,z⟫_ℂ = 0) (w : H) (c : ℝ) :
    ⟪w - c • Ω,z⟫_ℂ = ⟪w,z⟫_ℂ := by
  rw [inner_sub_left,← Complex.coe_smul,inner_smul_left,h,mul_zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
