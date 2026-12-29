module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Ride
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! A whole-plane operator preserving the prepared vectors restricts without any further projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light (Index mesh)
open Light.Ultra (operator operators vector)
open Light.Plane (nested nested_le Hilbert toWhole observe time count family Whole)
open Cone.Ray (Ambient smooth)
open scoped Topology ComplexInnerProductSpace


theorem pullback_action {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (j : E →ₗᵢ[ℂ] F) (A : F →L[ℂ] F) {S : Set E}
    (htotal : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (h : ∀ x ∈ S, ∃ y, j y = A (j x)) (x : E) :
    j (Light.Recover.pullback j A x) = A (j x) := by
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr htotal
  have he : j.toContinuousLinearMap.comp (Light.Recover.pullback j A) =
      A.comp j.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hd
    intro z hz
    obtain ⟨y,hy⟩ := h z hz
    have hv : Light.Recover.pullback j A z = y := by
      apply ext_inner_left ℂ
      intro w
      rw [Light.Recover.pullback_inner,← hy,j.inner_map_map]
    change j (Light.Recover.pullback j A z) = A (j z)
    rw [hv,hy]
  exact DFunLike.congr_fun he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
