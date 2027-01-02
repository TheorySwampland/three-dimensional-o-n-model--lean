module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The chosen complex null direction annihilates its coordinate and differentiates a radial power by lowering the exponent by two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

def coordinate : Point 2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
  I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

theorem coordinate_apply (p : Point 2) : coordinate p = (p 0:ℂ) + I * p 1 := rfl

theorem coordinate_step (p : Point 2) : step (axis 0) (axis 1) coordinate p = 0 := by
  rw [step,coordinate.hasFDerivAt.fderiv]
  simp [coordinate_apply,axis]

def radial (s : ℝ) (p : Point 2) : ℂ := (radius p ^ s : ℝ)

variable {p : Point 2} (hp : p ≠ 0)

include hp

theorem radial_smooth (s : ℝ) : ContDiffAt ℝ ∞ (radial s) p :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((radius_smooth hp).rpow_const_of_ne (radius_pos hp).ne')

theorem radial_partial (s : ℝ) (i : Fin 3) :
    fderiv ℝ (radial s) p (axis i) = (s:ℂ) * p i * radial (s-2) p := by
  have hn := (radius_pos hp).ne'
  have hh := (through ((radius_smooth hp).differentiableAt (by simp)) (axis i))
  have hd := hh.rpow_const (p := s) (Or.inl (by simpa using hn))
  simp only [zero_smul,add_zero,radius_partial hp] at hd
  have he := (through ((radial_smooth hp s).differentiableAt (by simp)) (axis i)).unique
    hd.ofReal_comp
  rw [he,radial,← Complex.ofReal_mul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [show s-1 = (s-2)+1 by ring,Real.rpow_add (radius_pos hp),Real.rpow_one]
  field_simp

theorem radial_step (s : ℝ) :
    step (axis 0) (axis 1) (radial s) p = (s:ℂ) * coordinate p * radial (s-2) p := by
  rw [step,radial_partial hp,radial_partial hp,coordinate_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
