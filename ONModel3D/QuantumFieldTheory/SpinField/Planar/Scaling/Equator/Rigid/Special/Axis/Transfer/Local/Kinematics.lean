module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Weyl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Local.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lorentz

/-! Assemble the magnetic wedge kinematics from the physical motions
and the two modular identifications in the same vacuum. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Margin (wedgeCoordinates)
open Projection.Entire (System)
open Projection.Gevrey (windows)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Modular.Bisognano

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    (S : System A (windows (5/4))) (hw : A.Represents W) (hW : IsWightmanMultiplet W)

local notation "N" => MagneticNet.net S
local notation "T" => translation S.regular S.adjoint hw hW
local notation "Y" => weyl S.regular S.adjoint hw hW
local notation "B" => lorentzBoost S.regular S.adjoint hw hW

theorem lorentz_image_of_coordinates (L : Matrix (Fin 3) (Fin 3) ℝ)
    (hL : IsProperOrthochronous L) {g : UniqueCFT.Geometry.Wedge.Point → UniqueCFT.Geometry.Wedge.Point}
    (hg : ∀ x, wedgeCoordinates (lorentzFrame L hL x) = g (wedgeCoordinates x))
    (O : Region) (ho : IsOpen O) :
    conjugate (lorentz S.regular S.adjoint hw hW L hL) ((N).alg O) = (N).alg (g '' O) := by
  rw [Margin.lorentz_image S.regular S.adjoint hw hW S L hL O ho, Set.image_image]
  simp_rw [hg]
  rw [← Set.image_image, Set.image_preimage_eq O wedgeCoordinates.surjective]

private theorem translated_image (p : UniqueCFT.Geometry.Wedge.Point) (O : Region) :
    conjugate (UniqueCFT.Modular.Table.translation T p) ((N).alg O) = (N).alg ((fun q => q+p) '' O) :=
  UniqueCFT.Modular.Table.translate_eq (translation_covariant S.regular S.adjoint hw hW S) p O

theorem weyl_image (a b : ℝ) (O : Region) (ho : IsOpen O) :
    conjugate ((Y).op a b) ((N).alg O) = (N).alg (weylMove a b '' O) := by
  have hr : conjugate (lorentzWeyl S.regular S.adjoint hw hW b) ((N).alg O) =
      (N).alg (weylMove 0 b '' O) :=
    lorentz_image_of_coordinates S hw hW (NullRotation.matrix b) (NullRotation.proper b)
      (lorentzFrame_weyl b) O ho
  rw [weyl_op, conjugate_mul, hr, translated_image S hw hW, Set.image_image]
  have he (p : UniqueCFT.Geometry.Wedge.Point) : weylMove 0 b p + (0,a,a*b) = weylMove a b p := by
    ext <;> simp [weylMove, nullMove]
    ring
  simp_rw [he]

theorem vertical_image (c : ℝ) (O : Region) :
    conjugate ((Y).vertical c) ((N).alg O) = (N).alg (nullMove 0 0 c '' O) := by
  have he (p : UniqueCFT.Geometry.Wedge.Point) : p + (0,0,c) = nullMove 0 0 c p := by
    ext <;> simp [nullMove]
  rw [weyl_vertical, translated_image S hw hW]
  simp_rw [he]

theorem boost_image {r : ℝ} (hr : 0 < r) (O : Region) (ho : IsOpen O) :
    conjugate (B (Real.log r)) ((N).alg O) = (N).alg (boost r '' O) :=
  lorentz_image_of_coordinates S hw hW _ _ (lorentzFrame_boost_log hr) O ho

def kinematics (hl : A.IsLocal)
    (hB : ∀ r : ℝ, 0 < r →
      boostAt (MagneticNet.ground S hl hw hW).vacuum ((N).cut 0) r = B (Real.log r))
    (hM : ∀ O : Region, IsOpen O →
      (mirror (MagneticNet.ground S hl hw hW).base).image ((N).alg O) =
        (N).alg (reflect ⁻¹' O)) :
    Kinematics (MagneticNet.ground S hl hw hW) where
  weyl := Y
  vacuum_weyl := vacuum_weyl S.regular S.adjoint hw hW
  vacuum_vertical := vacuum_vertical S.regular S.adjoint hw hW
  weyl_image := weyl_image S hw hW
  vertical_image c O _ := vertical_image S hw hW c O
  boost_image r hr O ho := by
    change conjugate (boostAt (MagneticNet.ground S hl hw hW).vacuum ((N).cut 0) r) ((N).alg O) = _
    rw [hB r hr]
    exact boost_image S hw hW hr O ho
  boost_weyl r hr a b := by
    change boostAt (MagneticNet.ground S hl hw hW).vacuum ((N).cut 0) r * (Y).op a b =
      (Y).op a (r*b) * boostAt (MagneticNet.ground S hl hw hW).vacuum ((N).cut 0) r
    rw [hB r hr]
    exact boost_weyl S.regular S.adjoint hw hW hr a b
  boost_vertical r hr c := by
    change boostAt (MagneticNet.ground S hl hw hW).vacuum ((N).cut 0) r * (Y).vertical c =
      (Y).vertical (r*c) * boostAt (MagneticNet.ground S hl hw hW).vacuum ((N).cut 0) r
    rw [hB r hr]
    exact boost_vertical S.regular S.adjoint hw hW hr c
  mirror_image := hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
