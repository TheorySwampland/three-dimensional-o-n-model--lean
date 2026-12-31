module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Dagger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Pure.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Algebra
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Finite digit algebras on a thermal row act isometrically. A
positive operator in their commutant induces a consistent family
of positive functionals on finite digit algebras. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Surface.Plane.Edge
open scoped Matrix.Norms.L2Operator

variable (β : Band)

local notation "Op" => Whole β →L[ℂ] Whole β
private def represented (s : Finset Bit) : Matrix (Row s) (Row s) ℂ →⋆ₐ[ℂ] Op where
  toFun := digit β s
  map_zero' := digit_zero β s
  map_one' := digit_one β s
  map_add' := digit_add β
  map_mul' := digit_mul β
  commutes' z := by rw [Algebra.algebraMap_eq_smul_one, digit_smul, digit_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' := digit_star β s

/-- No matrix norm is lost by representing a finite digit algebra on the whole plane. -/
theorem digit_isometric (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    ‖digit β s M‖ = ‖M‖ := by
  let Ω : Whole β := Planar.vacuum Recovery.Plane.face (XY.freeState β).toMeasure
  have hΩ : ‖Ω‖ = 1 := Planar.norm_vacuum _ _
  let : Nontrivial (Whole β) :=
    ⟨Ω, 0, fun h => one_ne_zero (hΩ.symm.trans (norm_eq_zero.mpr h))⟩
  exact NonUnitalStarAlgHom.norm_map (represented β s)
    (represented β s).toAlgHom.toRingHom.injective M

private theorem common_support {A B : Op}
    (ha : ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
      digit β s M = A)
    (hb : ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
      digit β s M = B) :
    ∃ s : Finset Bit, ∃ M N : Matrix (Row s) (Row s) ℂ,
      digit β s M = A ∧ digit β s N = B := by
  obtain ⟨s, M, rfl⟩ := ha
  obtain ⟨t, N, rfl⟩ := hb
  have h : s ⊆ s ∪ t := Finset.subset_union_left
  have k : t ⊆ s ∪ t := Finset.subset_union_right
  exact ⟨s ∪ t, _, _,
    (digit_extend β h M),
    (digit_extend β k N)⟩

def digits : StarSubalgebra ℂ Op where
  carrier := {A | ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
    digit β s M = A}
  add_mem' := by
    intro A B hA hB
    obtain ⟨s, M, N, rfl, rfl⟩ := common_support β hA hB
    refine ⟨s, M+N, ?_⟩
    rw [digit_add]
  mul_mem' := by
    intro A B hA hB
    obtain ⟨s, M, N, rfl, rfl⟩ := common_support β hA hB
    refine ⟨s, M*N, ?_⟩
    rw [digit_mul]
  algebraMap_mem' r := by
    refine ⟨∅, r • 1, ?_⟩
    rw [digit_smul, digit_one, Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    rintro A ⟨s, M, rfl⟩
    exact ⟨s, star M, digit_star β s M⟩

open Matrix ContinuousLinearMap
open Recovery.Plane.Sheet.Mirror.MatrixAction (join)
open scoped ComplexOrder ComplexConjugate

section
variable {β}
local notation "Ω" => unitVector β

def vacuumFunctional (A : Op) : Op →ₗ[ℂ] ℂ :=
  (innerSL ℂ Ω).toLinearMap.comp (A.toLinearMap.comp
    (ContinuousLinearMap.apply ℂ (Whole β) Ω).toLinearMap)

theorem vacuumFunctional_apply (A T : Op) :
    vacuumFunctional A T = inner ℂ Ω (A (T Ω)) := rfl
end

local notation "Ω" => unitVector β

private def digitLinear (s : Finset Bit) : Matrix (Row s) (Row s) ℂ →ₗ[ℂ] Op where
  toFun := digit β s
  map_add' := digit_add β
  map_smul' := digit_smul β

private theorem digit_single_split {s t : Finset Bit} (hd : Disjoint s t) (x y : Row s) :
    digit β s (Matrix.single x y 1) =
      ∑ z : Row t, digit β (s ∪ t)
        (Matrix.single ((split hd rfl).symm (x,z)) ((split hd rfl).symm (y,z)) 1) := by
  have hsum : (∑ z : Row t, digit β t (Matrix.single z z 1)) = 1 := by
    change (∑ z : Row t, digitLinear β t (Matrix.single z z 1)) = 1
    rw [← map_sum,Matrix.sum_single_one]
    exact digit_one β t
  calc
    _ = digit β s (Matrix.single x y 1) * (∑ z : Row t, digit β t (Matrix.single z z 1)) := by
      rw [hsum,mul_one]
    _ = ∑ z : Row t, digit β s (Matrix.single x y 1) * digit β t (Matrix.single z z 1) := by
      exact map_sum (ContinuousLinearMap.compL ℂ (Whole β) (Whole β) (Whole β)
        (digit β s (Matrix.single x y 1))) (fun z : Row t => digit β t (Matrix.single z z 1)) _
    _ = _ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← digit_join β hd]
      simp only [join,Matrix.single_kronecker_single,one_mul,Matrix.submatrix_single_equiv]

private theorem density_positive (A : Op) (hA : A.IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit β s X))
    (s : Finset Bit) :
    (Matrix.of (fun x y : Row s => vacuumFunctional A (digit β s (Matrix.single x y 1)))).PosSemidef := by
  let z : Row s := fun _ => false
  let L (x : Row s) := digit β s (Matrix.single z x 1)
  have hentry (x y : Row s) : inner ℂ (L x Ω) (A (L y Ω)) =
      vacuumFunctional A (digit β s (Matrix.single x y 1)) := by
    have hcomm' :
        digit β s (Matrix.single x z 1) (A (L y Ω)) =
          A (digit β s (Matrix.single x z 1) (L y Ω)) := by
      exact DFunLike.congr_fun (hcomm s (Matrix.single x z 1)).eq.symm (L y Ω)
    rw [← adjoint_inner_right (L x),← star_eq_adjoint]
    change inner ℂ Ω (star (digit β s (Matrix.single z x 1)) (A (L y Ω))) = _
    rw [← digit_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one,hcomm']
    change inner ℂ Ω (A (digit β s (Matrix.single x z 1) (digit β s (Matrix.single z y 1) Ω))) =
      vacuumFunctional A (digit β s (Matrix.single x y 1))
    have hprod : digit β s (Matrix.single x z 1) (digit β s (Matrix.single z y 1) Ω) =
        digit β s (Matrix.single x y 1) Ω := by
      simpa only [mul_apply_eq_comp,Matrix.single_mul_single_same,one_mul] using
        DFunLike.congr_fun (digit_mul β (Matrix.single x z 1) (Matrix.single z y 1)).symm Ω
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

def operatorNet (A : Op) (hA : A.IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit β s X)) :
    PositiveNet Bit where
  density s := Matrix.of fun x y => vacuumFunctional A (digit β s (Matrix.single x y 1))
  positive s := by exact density_positive β A hA hcomm s
  marginal := by
    intro s t u hd hu x y
    subst u
    simp only [Matrix.of_apply,← map_sum]
    rw [digit_single_split β hd x y]

theorem operatorNet_density (A : Op) (hA : A.IsPositive)
    (hcomm : ∀ (s : Finset Bit) (X : Matrix (Row s) (Row s) ℂ), Commute A (digit β s X))
    {s : Finset Bit} (x y : Row s) :
    (operatorNet β A hA hcomm).density s x y =
      vacuumFunctional A (digit β s (Matrix.single x y 1)) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
