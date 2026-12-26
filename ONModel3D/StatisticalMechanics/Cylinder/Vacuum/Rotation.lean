module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Simple
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Level
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! An orthogonal matrix gives a measure-preserving homeomorphism of
the entire layer, realizing the pointwise rotation predicate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

theorem isometric (g : GroupO N) (u v : SpinSpace N) :
    ⟪g.val.toEuclideanLin u, g.val.toEuclideanLin v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  have hm : g.val.conjTranspose * g.val = 1 := g.property.1
  apply PiLp.ext
  intro i
  change g.val.conjTranspose.mulVec (g.val.mulVec (fun j => v j)) i = v i
  rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]

def orthogonal (g : GroupO N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  (g.val.toEuclideanLin.isometryOfInner (isometric g)).toLinearIsometryEquiv rfl

theorem orthogonal_apply (g : GroupO N) (u : SpinSpace N) :
    (fun i => orthogonal g u i) = g.val.mulVec (fun i => u i) := rfl

/-- Apply the same orthogonal matrix to all sites of the layer. -/
def turn (L : ℕ+) (g : GroupO N) : Layer N L ≃ₜ Layer N L :=
  Charge.rotateLayer fun _ => orthogonal g

theorem turn_apply (g : GroupO N) (s : Layer N L) (x : Square L) :
    (turn L g s x).val = orthogonal g (s x).val := rfl

theorem rotates (g : GroupO N) (s : Layer N L) : Rotates g s (turn L g s) :=
  fun x => orthogonal_apply g (s x).val

theorem turn_eq {g : GroupO N} {s t : Layer N L} (h : Rotates g s t) :
    turn L g s = t := by
  funext x
  apply Subtype.ext
  exact PiLp.ext fun i => congrFun ((rotates g s x).trans (h x).symm) i

theorem turn_preserving (L : ℕ+) (g : GroupO N) :
    MeasurePreserving (turn L g) (law N L) (law N L) :=
  Charge.rotateLayer_preserving fun _ => orthogonal g

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
