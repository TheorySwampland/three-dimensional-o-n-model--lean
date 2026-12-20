module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.SharpProfile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Rotate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix

/-! The narrow-cone comparison. First impose the inequalities simultaneously
for a countable dense set of rotations. After clearing the denominators,
both inequalities are closed conditions on the rotation for each fixed
frequency. On a coordinate axis the two bounds agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory QFTInfra.Foundation TopologicalSpace
open scoped InnerProductSpace

private abbrev ProperRotation :=
  ↥{Q : Matrix (Fin 3) (Fin 3) ℝ | Q.transpose * Q = 1 ∧ Q.det = 1}

/-- The reflection taking a vector to an axis may reverse orientation.
In three dimensions its negative then has determinant one. -/
private theorem exists_axis_rotation (q : Point 2) :
    ∃ Q : ProperRotation, oneNorm (Q.val.mulVec q) ^ 2 = ∑ i, (q i)^2 ∧
      ‖Q.val.mulVec q‖ ^ 2 = ∑ i, (q i)^2 := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 q
  let r := ‖x‖
  let y : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 r
  have hy : ‖x‖ = ‖y‖ := by
    simp [y, r]
  let U := (Submodule.span ℝ ({x-y} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ.reflection
  have hu : U x = y := Submodule.reflection_sub hy
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  let Q := U.toMatrix B.toBasis B.toBasis
  have ho : Q.transpose * Q = 1 :=
    (U.toMatrix_mem_unitaryGroup B B).1
  have hrepr (z : EuclideanSpace ℝ (Fin 3)) : ⇑(B.toBasis.repr z) = z.ofLp := by
    funext i
    exact B.coe_toBasis_repr_apply z i
  have he : Q.mulVec q = Pi.single 0 r := by
    have h := LinearMap.toMatrix_mulVec_repr B.toBasis B.toBasis U.toLinearEquiv.toLinearMap x
    rw [hrepr, hrepr] at h
    change Q.mulVec q = (U x).ofLp at h
    rw [hu] at h
    exact h
  have hr : r^2 = ∑ i, (q i)^2 := by
    simp [r, x, EuclideanSpace.norm_sq_eq]
  have hn : oneNorm (Pi.single 0 r) = ‖r‖ := by
    simp [oneNorm, Pi.single_apply, apply_ite norm]
  have hd : Q.det ^ 2 = 1 := by
    simpa only [sq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det ho
  rcases sq_eq_one_iff.mp hd with h | h
  · refine ⟨⟨Q,ho,h⟩,?_⟩
    simp only [he, hn, Pi.norm_single, Real.norm_eq_abs, sq_abs, hr, and_self]
  · refine ⟨⟨-Q,by simp [ho],by norm_num [Matrix.det_neg,h]⟩,?_⟩
    have hneg (p : Point 2) : oneNorm (-p) = oneNorm p := by simp [oneNorm]
    simp only [Matrix.neg_mulVec, he, hneg, norm_neg, hn, Pi.norm_single, Real.norm_eq_abs,
      sq_abs, hr, and_self]

variable {a : ℝ} {h : Point 2 → ℝ}

theorem ae_eq_inverse_square
    (hs : ∀ᵐ q ∂volume, a / oneNorm q ^ 2 ≤ h q ∧ h q ≤ a / ‖q‖ ^ 2)
    (hr : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
      ∀ᵐ q ∂volume, h (Q.mulVec q) = h q) :
    ∀ᵐ q ∂volume, h q = a / (∑ i, (q i)^2) := by
  let P (q : Point 2) (Q : ProperRotation) :=
    a ≤ h q * oneNorm (Q.val.mulVec q)^2 ∧ h q * ‖Q.val.mulVec q‖^2 ≤ a
  have ht (Q : ProperRotation) : ∀ᵐ q ∂volume, P q Q := by
    have hm := preserving_rotation Q.val Q.property.1 Q.property.2
    filter_upwards [hm.quasiMeasurePreserving.ae (hs.and Critical.ae_frequency_pos),
      hr Q.val Q.property.1 Q.property.2] with q hq he
    have hp := hq.2.trans_le (norm_le_oneNorm _)
    unfold P
    rw [← he]
    exact ⟨(div_le_iff₀ (pow_pos hp 2)).mp hq.1.1, (le_div_iff₀ (pow_pos hq.2 2)).mp hq.1.2⟩
  have : Nonempty ProperRotation := ⟨⟨1, by simp⟩⟩
  have : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
  have hall : ∀ᵐ q ∂volume, ∀ n, P q (denseSeq ProperRotation n) :=
    ae_all_iff.mpr fun n => ht _
  filter_upwards [hall, Critical.ae_frequency_pos] with q hq hp
  have hc : Continuous fun Q : ProperRotation => Q.val.mulVec q :=
    continuous_subtypeVal.matrix_mulVec continuous_const
  have hclosed : IsClosed {Q | P q Q} :=
    (isClosed_le continuous_const (continuous_const.mul ((continuous_oneNorm.comp hc).pow 2))).inter
      (isClosed_le (continuous_const.mul (hc.norm.pow 2)) continuous_const)
  obtain ⟨Q,h₁,h₂⟩ := exists_axis_rotation q
  have he := (denseRange_denseSeq ProperRotation).induction_on (p := P q) Q hclosed hq
  unfold P at he
  rw [h₁,h₂] at he
  have hpos : 0 < ∑ i, (q i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (norm_pos_iff.mp hp)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  exact (eq_div_iff hpos.ne').mpr (le_antisymm he.2 he.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
