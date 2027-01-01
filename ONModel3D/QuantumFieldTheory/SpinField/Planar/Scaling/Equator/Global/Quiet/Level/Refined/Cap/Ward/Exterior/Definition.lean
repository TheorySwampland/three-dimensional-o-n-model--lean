module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compressed.Differential
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Read a radial vector against magnetic words in exterior point
coordinates. The inversion weights are included in the reading. -/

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

def image (w : Config 2 n) : Config 2 n := inversion ∘ w

theorem twice (w : Config 2 n) : image (image w) = w :=
  funext fun i => inv_twice (w i)

def value (v : Space G Δ) (l : Fin n → Fin 2) (w : Config 2 n) :=
  Stress.Insertion.Radial.size Δ (image w) * ⟪v,state G Δ l (image w)⟫

theorem value_image (v : Space G Δ) (l : Fin n → Fin 2) (x : Config 2 n) :
    value v l (image x) = Stress.Insertion.Radial.size Δ x * ⟪v,state G Δ l x⟫ := by
  rw [value,twice]

theorem outside (hw : Good (image w)) (k : Fin n) : w k ≠ 0 := by
  intro he
  exact hw.2.1 k (by simp [image,he,inversion])

theorem image_differentiable (hw : Good (image w)) :
    DifferentiableAt ℝ image w := by
  refine differentiableAt_pi.mpr fun i => ?_
  exact ((UniqueCFT.Kelvin.inv_smooth (outside hw i)).differentiableAt (by simp)).comp w
    (differentiableAt_apply i w)

theorem near (hw : Good (image w)) : ∀ᶠ u in 𝓝 w, Good (image u) :=
  (image_differentiable hw).continuousAt.eventually hw.eventually

theorem differentiable (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ)
    (l : Fin n → Fin 2) (hw : Good (image w)) : DifferentiableAt ℝ (value v l) w := by
  have hs : DifferentiableAt ℝ (Stress.Insertion.Radial.size Δ) (image w) :=
    (scale_smooth hw Δ Finset.univ).differentiableAt (by simp)
  have hp := image_differentiable hw
  exact (hs.comp w hp).mul ((differentiableAt_const v).inner ℝ
    ((state_deriv hc l hw).differentiableAt.comp w hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
