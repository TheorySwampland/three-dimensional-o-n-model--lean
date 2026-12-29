module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom

/-! The complex Gram matrix and normalized wave of an actual sampled pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix UniqueCFT.Entropy Light

theorem array_gram (A B : Patch) (p : Index) :
    let F := (A.array B p)ᵀ.map Complex.ofReal
    Fᴴ * F = (A.joint B p).map Complex.ofReal := by
  dsimp only
  ext i j
  simp only [A.joint_eq_array B p, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def,
    Complex.conj_ofReal]

theorem array_norm (A B : Patch) (p : Index) :
    ‖Wave.embed ((A.array B p).map Complex.ofReal)‖ = 1 :=
  Wave.norm_embed _ (A.array_trace B p)

theorem array_coords (A B : Patch) (p : Index)
    (h : A p.1 p.2.1 ∪ B p.1 p.2.1 ⊆ Plane.layer p.2.1) :
    Wave.permute (A.disjoint_bits B p) (A.fits B h)
      (Wave.embed ((A.array B p).map Complex.ofReal)) = Wave.state.val p :=
  Wave.permute_array _ _ _

theorem permute_conj_norm {α : Type*} [DecidableEq α] {s t U : Finset α}
    (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (Z : Wave.Space (UniqueCFT.Entropy.Pattern s × UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern (U \ (s ∪ t))) →L[ℂ]
      Wave.Space (UniqueCFT.Entropy.Pattern s × UniqueCFT.Entropy.Pattern t) (UniqueCFT.Entropy.Pattern (U \ (s ∪ t)))) :
    ‖(Wave.permute hd hu).conjStarAlgEquiv Z‖ = ‖Z‖ :=
  StarAlgEquiv.norm_map (Wave.permute hd hu).conjStarAlgEquiv Z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
