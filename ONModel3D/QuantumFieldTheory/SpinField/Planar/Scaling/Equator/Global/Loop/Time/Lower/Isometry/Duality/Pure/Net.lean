module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Dagger
public import UniqueCFT.Entropy.StateNet
import Mathlib.Analysis.InnerProductSpace.Positive

/-! A positive whole-plane operator commuting with every finite reading
gives a compatible positive family of local matrices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open MeasureTheory Matrix UniqueCFT.Entropy ContinuousLinearMap
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Light.Edge (digit digit_add digit_smul digit_mul digit_star digit_one digit_join)
open Light.Plane (Whole vacuum)
open NonGaussian (betaChi)
open Recovery.Plane.Sheet.Mirror.MatrixAction (join)
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

local notation "Op" => Whole ν →L[ℂ] Whole ν

abbrev digitVacuum (ν : ProbabilityMeasure Config) : Whole ν := (vacuum ν).val 0

local notation "Ω" => digitVacuum ν

@[expose] def vacuumFunctional (A : Op) : Op →ₗ[ℂ] ℂ :=
  (innerSL ℂ Ω).toLinearMap.comp (A.toLinearMap.comp
    (ContinuousLinearMap.apply ℂ (Whole ν) Ω).toLinearMap)

theorem vacuumFunctional_apply (A T : Op) :
    vacuumFunctional A T = inner ℂ Ω (A (T Ω)) := rfl

private def digitLinear (s : Finset Bit) : Matrix (Row s) (Row s) ℂ →ₗ[ℂ] Op where
  toFun := digit hν s
  map_add' := digit_add hν
  map_smul' := digit_smul hν

private theorem digit_single_split {s t : Finset Bit} (hd : Disjoint s t) (x y : Row s) :
    digit hν s (Matrix.single x y 1) =
      ∑ z : Row t, digit hν (s ∪ t)
        (Matrix.single ((split hd rfl).symm (x,z)) ((split hd rfl).symm (y,z)) 1) := by
  have hsum : (∑ z : Row t, digit hν t (Matrix.single z z 1)) = 1 := by
    change (∑ z : Row t, digitLinear hν t (Matrix.single z z 1)) = 1
    rw [← map_sum,Matrix.sum_single_one]
    exact digit_one hν t
  calc
    _ = digit hν s (Matrix.single x y 1) * (∑ z : Row t, digit hν t (Matrix.single z z 1)) := by
      rw [hsum,mul_one]
    _ = ∑ z : Row t, digit hν s (Matrix.single x y 1) * digit hν t (Matrix.single z z 1) := by
      exact map_sum (ContinuousLinearMap.compL ℂ (Whole ν) (Whole ν) (Whole ν)
        (digit hν s (Matrix.single x y 1))) (fun z : Row t => digit hν t (Matrix.single z z 1)) _
    _ = _ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← digit_join hν hd]
      simp only [join,Matrix.single_kronecker_single,one_mul,Matrix.submatrix_single_equiv]

private theorem density_positive (A : Op) (hA : A.IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit hν s X))
    (s : Finset Bit) :
    (Matrix.of (fun x y : Row s => vacuumFunctional A (digit hν s (Matrix.single x y 1)))).PosSemidef := by
  let z : Row s := fun _ => false
  let L (x : Row s) := digit hν s (Matrix.single z x 1)
  have hentry (x y : Row s) : inner ℂ (L x Ω) (A (L y Ω)) =
      vacuumFunctional A (digit hν s (Matrix.single x y 1)) := by
    have hcomm' :
        digit hν s (Matrix.single x z 1) (A (L y Ω)) =
          A (digit hν s (Matrix.single x z 1) (L y Ω)) := by
      exact DFunLike.congr_fun (hcomm s (Matrix.single x z 1)).eq.symm (L y Ω)
    rw [← adjoint_inner_right (L x),← star_eq_adjoint]
    change inner ℂ Ω (star (digit hν s (Matrix.single z x 1)) (A (L y Ω))) = _
    rw [← digit_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one,hcomm']
    change inner ℂ Ω (A (digit hν s (Matrix.single x z 1) (digit hν s (Matrix.single z y 1) Ω))) =
      vacuumFunctional A (digit hν s (Matrix.single x y 1))
    have hprod : digit hν s (Matrix.single x z 1) (digit hν s (Matrix.single z y 1) Ω) =
        digit hν s (Matrix.single x y 1) Ω := by
      simpa only [mul_apply_eq_comp,Matrix.single_mul_single_same,one_mul] using
        DFunLike.congr_fun (digit_mul hν (Matrix.single x z 1) (Matrix.single z y 1)).symm Ω
    rw [hprod,vacuumFunctional_apply]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.ext
    intro x y
    simp only [Matrix.conjTranspose_apply,Matrix.of_apply,← hentry]
    exact (inner_conj_symm (A (L x Ω)) (L y Ω)).trans (hA.inner_left_eq_inner_right _ _)
  · intro v
    have h := hA.inner_nonneg_right (∑ x : Row s, v x • L x Ω)
    convert h using 1
    simp only [dotProduct,Matrix.mulVec,Matrix.of_apply,← hentry,Pi.star_apply,
      Finset.mul_sum,map_sum,map_smul,sum_inner,inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hl := inner_smul_left (𝕜 := ℂ) (L x Ω) (v y • A (L y Ω)) (v x)
    have hr := inner_smul_right (𝕜 := ℂ) (L x Ω) (A (L y Ω)) (v y)
    rw [hl,hr,← Complex.star_def,mul_comm (v y)]

@[expose] def operatorNet (A : Op) (hA : A.IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit hν s X)) :
    PositiveNet Bit where
  density s := Matrix.of fun x y => vacuumFunctional A (digit hν s (Matrix.single x y 1))
  positive s := by exact density_positive hν A hA hcomm s
  marginal := by
    intro s t u hd hu x y
    subst u
    simp only [Matrix.of_apply,← map_sum]
    rw [digit_single_split hν hd x y]

theorem operatorNet_density (A : Op) (hA : A.IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit hν s X))
    {s : Finset Bit} (x y : Row s) :
    (operatorNet hν A hA hcomm).density s x y =
      vacuumFunctional A (digit hν s (Matrix.single x y 1)) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
