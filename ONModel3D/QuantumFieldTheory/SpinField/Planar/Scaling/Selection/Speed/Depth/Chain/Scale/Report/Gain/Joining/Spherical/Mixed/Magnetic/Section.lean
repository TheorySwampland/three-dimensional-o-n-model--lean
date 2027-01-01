module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pull
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-! Choose a linear representative on the quotient tested by
all exterior words. For an admissible state its representative
has the same tests and belongs to the same chart domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Network Network.Flow Network.Flow.Mark
open Mixed.Terminal (Same)
open scoped Classical

variable {L : Space ℝ →ₗ[ℝ] ℝ} {x y : Space ℝ}

theorem same_affine (h : Similar L) (hs : Same L x y) (q : Sphere) :
    Same L (affine ℝ q x) (affine ℝ q y) := by
  intro a
  have he := hs (affine ℝ (undo q) a)
  rw [← h q,← h q (affine ℝ (undo q) a*y),map_mul (affine ℝ q),map_mul (affine ℝ q),affine_undo] at he
  exact he

def tests (L : Space ℝ →ₗ[ℝ] ℝ) : Space ℝ →ₗ[ℝ] Space ℝ →ₗ[ℝ] ℝ :=
  ((LinearMap.mul ℝ _).compr₂ L).flip

private theorem choose_on_range {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (e : X →ₗ[ℝ] Y) :
    ∃ R : Y →ₗ[ℝ] X, ∀ x, e (R (e x)) = e x := by
  obtain ⟨B,hB⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  obtain ⟨R,hR⟩ := B.exists_extend
  refine ⟨R,fun x => ?_⟩
  have he : R (e x) = B (e.rangeRestrict x) := DFunLike.congr_fun hR (e.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hB (e.rangeRestrict x))

theorem representative (L : Space ℝ →ₗ[ℝ] ℝ) (V : Submodule ℝ (Space ℝ)) :
    ∃ T : Module.End ℝ (Space ℝ), (∀ x, T x ∈ V) ∧
      (∀ x ∈ V, Same L (T x) x) ∧ ∀ x y, Same L x y → T x = T y := by
  let e := (tests L).comp V.subtype
  obtain ⟨R,hR⟩ := choose_on_range e
  refine ⟨V.subtype.comp (R.comp (tests L)),fun x => (R _).property,?_,?_⟩
  · intro x hx
    exact DFunLike.congr_fun (hR ⟨x,hx⟩)
  intro x y hxy
  have he : tests L x = tests L y := LinearMap.ext hxy
  exact congrArg (V.subtype ∘ R) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
