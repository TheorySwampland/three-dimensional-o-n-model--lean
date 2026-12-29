module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Duality.Scalar
import UniqueCFT.Entropy.Kosaki.Kaplansky.Density

/-! Real Kaplansky density applied to the complex algebra of represented digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open UniqueCFT.Entropy

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ _
local instance : IsScalarTower ℝ ℂ H := IsScalarTower.restrictScalars ℝ ℂ H

local notation "RealMap" => H →L[ℝ] H
local notation "Map" => H →L[ℂ] H

private theorem restrict_star (A : Map) :
    (star A).restrictScalars ℝ = star (A.restrictScalars ℝ) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  exact congrArg RCLike.re (A.adjoint_inner_left y x)

private def toReal (S : StarSubalgebra ℂ Map) : StarSubalgebra ℝ RealMap where
  carrier := {A | ∃ B ∈ S, B.restrictScalars ℝ = A}
  add_mem' := by
    rintro A B ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a+b, S.add_mem ha hb, rfl⟩
  mul_mem' := by
    rintro A B ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a*b, S.mul_mem ha hb, rfl⟩
  algebraMap_mem' r := by
    refine ⟨(r:ℂ) • (1 : Map), S.smul_mem (S.one_mem) _, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  star_mem' := by
    rintro A ⟨a, ha, rfl⟩
    exact ⟨star a, S.star_mem' ha, restrict_star a⟩

private theorem toReal_centralizer (S : StarSubalgebra ℂ Map) (Y : Map)
    (hY : Y ∈ (S : Set Map).centralizer.centralizer) :
    Y.restrictScalars ℝ ∈ (toReal S : Set RealMap).centralizer.centralizer := by
  apply Set.mem_centralizer_iff.mpr
  intro A hA
  have hs (z : ℂ) (x : H) : A (z • x) = z • A x := by
    have h : ((z • (1 : Map)).restrictScalars ℝ) ∈ toReal S :=
      ⟨_, S.smul_mem S.one_mem z, rfl⟩
    exact DFunLike.congr_fun (Set.mem_centralizer_iff.mp hA _ h).symm x
  let T : Map := {
    toFun := A
    map_add' := map_add A
    map_smul' := hs
    cont := A.continuous }
  have hT : T ∈ (S : Set Map).centralizer := by
    apply Set.mem_centralizer_iff.mpr
    intro B hB
    have h : B.restrictScalars ℝ ∈ toReal S := ⟨B, hB, rfl⟩
    exact ContinuousLinearMap.ext fun x =>
      DFunLike.congr_fun (Set.mem_centralizer_iff.mp hA _ h) x
  exact ContinuousLinearMap.ext fun x =>
    DFunLike.congr_fun (Set.mem_centralizer_iff.mp hY _ hT) x

private theorem complex_bounded (S : StarSubalgebra ℂ Map) (Y : Map)
    (hY : Y ∈ (S : Set Map).centralizer.centralizer) {K : ℝ} (hk : ‖Y‖ < K)
    (w : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ∈ S, ‖T‖ ≤ K ∧ ∀ z ∈ w, ‖T z - Y z‖ ≤ ε := by
  have hK : ‖Y.restrictScalars ℝ‖ < K := by rwa [ContinuousLinearMap.norm_restrictScalars]
  obtain ⟨_, ⟨T, hT, rfl⟩, ht, he⟩ :=
    Kosaki.Kaplansky.exists_bounded (toReal_centralizer S Y hY) hK w hε
  rw [ContinuousLinearMap.norm_restrictScalars] at ht
  refine ⟨T, hT, ht.le, fun z hz => ?_⟩
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (he z hz).1.le

end

open MeasureTheory StatisticalMechanics
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Light.Plane (Whole)
open Light.Edge
open NonGaussian (betaChi)
open scoped Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

local notation "Op" => Whole ν →L[ℂ] Whole ν

/-- Bounded finite digit approximants for a prescribed finite list of vectors. -/
theorem dense (Y : Op) {K : ℝ} (hk : ‖Y‖ < K)
    (w : Finset (Whole ν)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset Bit, ∃ M : Matrix (Row s) (Row s) ℂ,
      ‖M‖ ≤ K ∧ ∀ z ∈ w, ‖digit hν s M z - Y z‖ ≤ ε := by
  have hY : Y ∈ (digits hν : Set Op).centralizer.centralizer := by
    apply Set.mem_centralizer_iff.mpr
    intro A hA
    obtain ⟨c, rfl⟩ := scalar hν A (fun s M =>
      (Set.mem_centralizer_iff.mp hA _ (show digit hν s M ∈ digits hν from ⟨s, M, rfl⟩)).symm)
    ext x : 1
    exact (map_smul Y c x).symm
  obtain ⟨_, ⟨s, M, rfl⟩, h, he⟩ := complex_bounded (digits hν) Y hY hk w hε
  rw [digit_isometric] at h
  exact ⟨s, M, h, he⟩

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
