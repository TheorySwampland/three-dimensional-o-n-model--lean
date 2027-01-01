module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Definition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! Moving every exterior point in the negative coordinate direction
is the special conformal generator on the reflected test. -/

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

open Stress.Insertion.Radial.Compressed (act act_axis inverseShift)

private theorem path (v : Space G Δ) (l : Fin n → Fin 2) (hw : Good (image w))
    (i : Fin 3) (t : ℝ) :
    value v l (w + t • -translation n i) =
      Stress.Insertion.Radial.size Δ (image w) * ⟪v,multiplier Δ (image w) i t •
        state G Δ l (twist (image w) i t)⟫ := by
  let a := hw.word l
  have he : a.outer = w := twice w
  have hx : image (w + t • -translation n i) = inverseShift a (t • axis i) := by
    funext k
    simp only [image,Function.comp_apply,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,translation,
      inverseShift,he,smul_neg,sub_eq_add_neg]
  have hp := (size_pos Δ hw).ne'
  have hm : a.scale Δ = Stress.Insertion.Radial.size Δ (image w) := rfl
  have ha : multiplier Δ (image w) i t • state G Δ l (twist (image w) i t) =
      act G Δ a (1,t • axis i) := (act_axis G Δ a i t).symm
  rw [ha,act,Stress.Insertion.Radial.Compressed.weight,value,hx]
  dsimp only
  rw [energy_one,one_mul,one_smul,hm,real_inner_smul_right,← mul_assoc,mul_div_cancel₀ _ hp]
  rfl

theorem derivative_translation (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ)
    (l : Fin n → Fin 2) (hw : Good (image w)) (i : Fin 3) :
    fderiv ℝ (value v l) w (translation n i) =
      -(Stress.Insertion.Radial.size Δ (image w) * ⟪v,K G Δ l (image w) i⟫) := by
  have hd := through (differentiable hc v l hw) (-translation n i)
  have he := ((hasDerivAt_const (0:ℝ) v).inner ℝ (twist_state hc l hw i)).const_mul
    (Stress.Insertion.Radial.size Δ (image w))
  rw [inner_zero_left,add_zero] at he
  have hu := hd.unique (he.congr_of_eventuallyEq (Eventually.of_forall (path v l hw i)))
  rwa [map_neg,neg_eq_iff_eq_neg] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Exterior
end
