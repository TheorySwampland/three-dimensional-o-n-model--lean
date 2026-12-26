module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Observation
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Tensor
import Mathlib.Tactic

/-! Keep the column of a tensor matrix coefficient fixed during the Haar
average. Left invariance then gives equivariance in the row indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

open MeasureTheory
open scoped ENNReal

theorem observe_add (R : Action N d) (x y : Carrier d) (g : GroupO N) :
    observe R (x+y) g = observe R x g + observe R y g :=
  map_add ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin d)).toLinearMap.comp (R g⁻¹)) x y

theorem observe_smul (R : Action N d) (c : ℂ) (x : Carrier d) (g : GroupO N) :
    observe R (c • x) g = c * observe R x g :=
  map_smul ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin d)).toLinearMap.comp (R g⁻¹)) c x

variable [Fintype J]

theorem integrable_product (hR : IsType R) (i j : J → Fin N) (v : Carrier d) :
    Integrable (fun g => entry g i j * observe R v g) Measure.haar :=
  ((continuous_entry i j).mul (continuous_observe hR v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def averaged (hR : IsType R) (j : J → Fin N) : Carrier d →ₗ[ℂ] Tensor N J where
  toFun v i := ∫ g, entry g i j * observe R v g ∂Measure.haar
  map_add' v w := by
    funext i
    simp only [Pi.add_apply,observe_add,mul_add]
    exact integral_add (integrable_product hR i j v) (integrable_product hR i j w)
  map_smul' c v := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,observe_smul]
    simp_rw [mul_left_comm _ c, integral_const_mul]

theorem averaged_apply (hR : IsType R) (j : J → Fin N) (v : Carrier d) (i : J → Fin N) :
    averaged hR j v i = ∫ g, entry g i j * observe R v g ∂Measure.haar := rfl

variable [DecidableEq J]

theorem averaged_equivariant (hR : IsType R) (j : J → Fin N) (h : GroupO N) (v : Carrier d) :
    averaged hR j (R h v) = rotate h (averaged hR j v) := by
  funext i
  rw [averaged_apply,← integral_mul_left_eq_self _ h,rotate_apply]
  simp only [observe_mul,entry_mul,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (integrable_product hR k j v).const_mul (entry h i k))]
  simp only [integral_const_mul,averaged_apply]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
