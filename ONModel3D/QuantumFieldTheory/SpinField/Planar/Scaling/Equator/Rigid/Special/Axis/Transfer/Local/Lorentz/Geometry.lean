module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Lorentz
public import UniqueCFT.Conformal.Modular.Bisognano.WeylRotation
public import UniqueCFT.Conformal.Diamond.BoostGeometry

/-! Identify the Lorentz matrices for null rotations and boosts in
the same wedge coordinates as the physical translations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom Matrix
open UniqueCFT.Geometry
open UniqueCFT.Diamond (boostMatrix boostMatrix_proper boostMatrix_adjoint)
open Margin (wedgeCoordinates)
open UniqueCFT.Modular.Bisognano

theorem lorentzFrame_weyl (b : ℝ) (x : Point 2) :
    wedgeCoordinates (lorentzFrame (NullRotation.matrix b) (NullRotation.proper b) x) =
      Wedge.weylMove 0 b (wedgeCoordinates x) := by
  rw [lorentzFrame_apply]
  have he (y : Point 2) : wedgeCoordinates y = UniqueCFT.Diamond.nullFrame y := by
    rw [Margin.wedgeCoordinates_apply]
    rfl
  have hm : NullRotation.rotation b x = NullRotation.matrix b *ᵥ x := by rfl
  simpa only [he, hm, Wedge.weylMove, zero_mul] using NullRotation.coordinates b x

theorem lorentzFrame_boost (t : ℝ) (x : Point 2) :
    wedgeCoordinates (lorentzFrame (boostMatrix 0 t) (boostMatrix_proper 0 t) x) =
      Wedge.boost (Real.exp t) (wedgeCoordinates x) := by
  rw [lorentzFrame_apply]
  have htime : (boostMatrix 0 t *ᵥ x) 0 = Real.cosh t * x 0 + Real.sinh t * x 1 := by
    simp [boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  have hz : (boostMatrix 0 t *ᵥ x) 1 = Real.sinh t * x 0 + Real.cosh t * x 1 := by
    simp [boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  have hy : (boostMatrix 0 t *ᵥ x) 2 = x 2 := by
    simp [boostMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Margin.wedgeCoordinates_apply, Wedge.ofSpaceTime, Wedge.boost, htime, hz, hy,
    Real.cosh_eq, Real.sinh_eq, div_eq_mul_inv, ← Real.exp_neg]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp <;> ring

theorem lorentzFrame_boost_log {r : ℝ} (hr : 0 < r) (x : Point 2) :
    wedgeCoordinates (lorentzFrame (boostMatrix 0 (Real.log r))
      (boostMatrix_proper 0 (Real.log r)) x) = Wedge.boost r (wedgeCoordinates x) := by
  rw [lorentzFrame_boost, Real.exp_log hr]

theorem lorentzTest_weyl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ℝ) (f : SchwartzMap (Point 2) F) (p : Wedge.Point) :
    lorentzTest (NullRotation.matrix b) (NullRotation.proper b) f (wedgeCoordinates.symm p) =
      f (wedgeCoordinates.symm (Wedge.weylMove 0 (-b) p)) := by
  rw [lorentzTest_apply, NullRotation.adjoint, ← lorentzFrame_apply _ (NullRotation.proper (-b))]
  congr 1
  apply wedgeCoordinates.injective
  simp only [lorentzFrame_weyl, ContinuousLinearEquiv.apply_symm_apply]

theorem lorentzTest_boost {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : ℝ) (f : SchwartzMap (Point 2) F) (p : Wedge.Point) :
    lorentzTest (boostMatrix 0 t) (boostMatrix_proper 0 t) f (wedgeCoordinates.symm p) =
      f (wedgeCoordinates.symm (Wedge.boost (Real.exp t)⁻¹ p)) := by
  rw [lorentzTest_apply, boostMatrix_adjoint, ← lorentzFrame_apply _ (boostMatrix_proper 0 (-t))]
  congr 1
  apply wedgeCoordinates.injective
  simp only [lorentzFrame_boost, ContinuousLinearEquiv.apply_symm_apply, Real.exp_neg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (hW : IsWightmanMultiplet W)

@[expose] def lorentzWeyl (b : ℝ) : Wedge.Motion E :=
  lorentz hr had hw hW (NullRotation.matrix b) (NullRotation.proper b)

@[expose] def lorentzBoost (t : ℝ) : Wedge.Motion E :=
  lorentz hr had hw hW (boostMatrix 0 t) (boostMatrix_proper 0 t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
