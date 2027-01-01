module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Translation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! On exterior words the ordinary translation of a radial test acts
by the special vector field and its scalar weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior

open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (axis inversion ScalarStressKernel)
open Stress.Insertion.Radial
open Stress.Geometry (radius_pos)
open Filter
open scoped Topology RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {n : ℕ}
    {w x : Config 2 n} {v : Space G Δ}

theorem derivative_special (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ)
    (l : Fin n → Fin 2) (hw : Good (image w)) (i : Fin 3) :
    Stress.Insertion.Radial.size Δ (image w) * ⟪v,P G Δ l (image w) i⟫ =
      -fderiv ℝ (value v l) w (special w i) - specialCoefficient Δ w i * value v l w := by
  have h₁ := image_step hw i
  rw [twice] at h₁
  have hd : HasFDerivAt (value v l) (fderiv ℝ (value v l) w)
      (image (step (image w) i 0)) := by
    rw [step_zero,twice]
    exact (differentiable hc v l hw).hasFDerivAt
  have he := hd.comp_hasDerivAt 0 h₁
  have ht := (size_step Δ hw i).mul
    ((hasDerivAt_const (0:ℝ) v).inner ℝ (step_state hc l hw i))
  simp only [step_zero,twice,inner_zero_left,add_zero] at ht
  have hh := he.unique (ht.congr_of_eventuallyEq
    (Eventually.of_forall fun t => value_image v l (step (image w) i t)))
  rw [map_neg] at hh
  rw [value]
  linarith only [hh]

theorem special_primary (hc : G.IsConformal (fun _ => Δ)) (hv : Lowest v)
    (l : Fin n → Fin 2) (hw : Good (image w)) (i : Fin 3) :
    fderiv ℝ (value v l) w (special w i) = -specialCoefficient Δ w i * value v l w := by
  have he := derivative_special hc v l hw i
  have hh : ⟪v,P G Δ l (image w) i⟫ = 0 := hv.translated l hw (axis i)
  rw [hh,mul_zero] at he
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
