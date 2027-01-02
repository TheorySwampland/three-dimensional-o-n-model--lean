module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Tangent
import Mathlib.Tactic.Ring

/-! Both the true derivative and one translated marked reading are real-linear functionals on the same test space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density

open Reference Finset PowerSeries WordJet
open Actual.Ancestor.Insert (pair)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Finset Site} (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (v : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

def observed : ((↥S → A) → ℝ) →ₗ[ℝ] Direction where
  toFun f := Profile.test U s (-(j:ℤ)) f x
  map_add' f g := by simp only [Profile.test,Pi.add_apply,map_add,add_mul,sum_add_distrib]
  map_smul' r f := by
    simp only [Profile.test,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,mul_sum,
      RingHom.id_apply,smul_eq_C_mul]

def single (c : Site) : ((↥S → A) → ℝ) →ₗ[ℝ] Direction where
  toFun f := hole U s j v x y c f
  map_add' f g := by
    simp only [hole,pair,Lag.read,probe,Function.comp_apply,Pi.add_apply,
      map_add,mul_add,sum_add_distrib,add_mul]
    ring
  map_smul' r f := by
    simp only [hole,pair,Lag.read,probe,Function.comp_apply,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,smul_eq_C_mul,map_mul]
    simp_rw [mul_left_comm _ (C r),← mul_sum]
    ring

variable [FiniteDimensional ℝ X]

def slope : ((↥S → A) → ℝ) →ₗ[ℝ] Direction where
  toFun f := tangent (Profile.test U s (-(j:ℤ)) f) x y
  map_add' f g := by
    have he : Profile.test U s (-(j:ℤ)) (f+g) = fun z =>
        Profile.test U s (-(j:ℤ)) f z + Profile.test U s (-(j:ℤ)) g z :=
      funext fun z => map_add (observed U s j z) f g
    rw [he,tangent_add (Profile.test_graded _ _ _ f) (Profile.test_graded _ _ _ g)]
  map_smul' r f := by
    have he : Profile.test U s (-(j:ℤ)) (r • f) = fun z =>
        C r * Profile.test U s (-(j:ℤ)) f z := by
      funext z
      exact (map_smul (observed U s j z) r f).trans (smul_eq_C_mul _ _)
    rw [he,tangent_mul (Arm.Graded.constant _) (Profile.test_graded _ _ _ f),
      tangent_const,zero_mul,zero_add,RingHom.id_apply,smul_eq_C_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density
end
