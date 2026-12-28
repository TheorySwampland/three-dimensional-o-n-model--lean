module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Angle.Test

/-!
# Quadratic tests for the two weak divergences

The derivative of the cutoff is supported in the open annulus.
Two linear factors leave the support there and produce the first
moments in the compatibility identity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Multiple.Expansion.Window (coord)
open Multiple.Expansion.Window.Table (ringRegion)
open scoped Topology ContDiff

def quadratic (g : RealTest) (a b j : Fin 3) : RealTest :=
  SchwartzMap.smulLeftCLM ℝ (coord a)
    (SchwartzMap.smulLeftCLM ℝ (coord b) (wardPartial ℝ j g))

theorem quadratic_apply (g : RealTest) (a b j : Fin 3) (x : Point 2) :
    quadratic g a b j x = x a * (x b * wardPartial ℝ j g x) := by
  rw [quadratic, SchwartzMap.smulLeftCLM_apply_apply (coord a).hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply (coord b).hasTemperateGrowth]
  rfl

theorem quadratic_support {g : RealTest} (hcut : ∀ j, tsupport ⇑(wardPartial ℝ j g) ⊆ ringRegion)
    (a b j : Fin 3) : tsupport ⇑(quadratic g a b j) ⊆ ringRegion := by
  refine Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport _)) (hcut j)
  intro x hx
  by_contra h
  exact Function.mem_support.mp hx (by rw [quadratic_apply, image_eq_zero_of_notMem_tsupport h,
    mul_zero, mul_zero])

theorem partial_comm (g : RealTest) (i j : Fin 3) (x : Point 2) :
    wardPartial ℝ i (wardPartial ℝ j g) x = wardPartial ℝ j (wardPartial ℝ i g) x := by
  have hd := ((g.smooth ⊤).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (a b : Fin 3) : wardPartial ℝ a (wardPartial ℝ b g) x =
      fderiv ℝ (fderiv ℝ g) x (Pi.single a 1) (Pi.single b 1) := by
    have hv := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b 1 : Point 2) x)
    rw [wardPartial_apply, show ⇑(wardPartial ℝ b g) =
      (fun y => fderiv ℝ g y (Pi.single b 1)) from funext (wardPartial_apply b g), hv.fderiv]
    simp
  rw [he, he]
  exact ((g.smooth ⊤).contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem partial_quadratic (g : RealTest) (a b j i : Fin 3) (x : Point 2) :
    wardPartial ℝ i (quadratic g a b j) x =
      (if i = a then x b * wardPartial ℝ j g x else 0) +
      (if i = b then x a * wardPartial ℝ j g x else 0) +
      x a * x b * wardPartial ℝ i (wardPartial ℝ j g) x := by
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) a x).fun_mul
    ((hasFDerivAt_apply (𝕜 := ℝ) b x).fun_mul
      (wardPartial ℝ j g).differentiableAt.hasFDerivAt)
  rw [wardPartial_apply, show ⇑(quadratic g a b j) =
    (fun y => y a * (y b * wardPartial ℝ j g y)) from funext (quadratic_apply g a b j),
    hd.fderiv, wardPartial_apply i]
  simp only [ContinuousLinearMap.proj_apply, add_apply, smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> first | ring1 | grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision
end
