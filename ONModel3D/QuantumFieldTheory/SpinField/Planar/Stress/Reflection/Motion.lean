module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Chart
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# From hyperplane reflections to all similarities

The Cartan–Dieudonné factorization is applied in Euclidean norm.
We transport it to coordinate matrices, since the spacetime points
in the kernels themselves carry the product norm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

namespace Mirror

open UniqueCFT (sqLength sqLength_pos sqLength_smul radius_sq)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (inversionMatrix)
open StressTensor.TwoPoint (reflection_apply reflection_orthogonal reflection_scale reflection_sq)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

theorem Similar.identity : Similar G Δ 1 1 := by
  intro n l x _
  simp only [Function.comp_def, transform_one, Matrix.one_mulVec, one_smul, Real.one_rpow, one_mul]

theorem Similar.mul {Q R : Tensor} {r s : ℝ} (hQ : Similar G Δ Q r)
    (hR : Similar G Δ R s) (hr : 0 < r) (hs : 0 < s) (ho : R.transpose * R = 1) :
    Similar G Δ (Q * R) (r * s) := by
  intro n l x hx
  have hd : Function.Injective (fun i => s • R.mulVec (x i)) := by
    simpa only [Function.comp_def, StressTensor.Primary.move, add_zero] using
      (StressTensor.Primary.move_injective ho 0 hs).comp hx
  have he := hQ n (transform R ∘ l) _ hd
  rw [hR n l x hx] at he
  simpa only [Function.comp_def, transform_mul, dimension_transform, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, smul_smul, Real.mul_rpow hr.le hs.le, mul_assoc] using he

theorem unit_reflection (ht : Translates G) (hi : Inverts G Δ) (b : Point 2) :
    Similar G Δ (inversionMatrix b) 1 := by
  by_cases hb : b = 0
  · simpa [hb, inversionMatrix] using (Similar.identity (G := G) (Δ := Δ))
  have hs : 0 < Real.sqrt (sqLength b) := Real.sqrt_pos.2 (sqLength_pos hb)
  have hn := (inv_pos.2 hs).ne'
  have he := scaled_reflection ht hi (smul_ne_zero hn hb)
  rwa [reflection_scale hn, sqLength_smul, inv_pow, Real.sq_sqrt (sqLength_pos hb).le,
    inv_mul_cancel₀ (sqLength_pos hb).ne'] at he

theorem dilation (ht : Translates G) (hi : Inverts G Δ) {r : ℝ} (hr : 0 < r) :
    Similar G Δ 1 r := by
  let b := StressTensor.TwoPoint.axis
  have hb : b ≠ 0 := StressTensor.TwoPoint.axis_ne
  have hq : sqLength b = 1 := by
    rw [← radius_sq, show QFTModel.Ising3D.QuantumFieldTheory.radius b = 1 from
      StressTensor.TwoPoint.axis_radius, one_pow]
  have hs := (Real.sqrt_pos.2 hr).ne'
  have he := scaled_reflection ht hi (smul_ne_zero hs hb)
  rw [reflection_scale hs, sqLength_smul, hq, mul_one, Real.sq_sqrt hr.le] at he
  have h := he.mul (unit_reflection ht hi b) hr one_pos (reflection_orthogonal hb)
  rwa [reflection_sq hb, mul_one] at h

private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem ofLp_reflection (u x : E) :
    ((ℝ ∙ u)ᗮ.reflection x).ofLp = (inversionMatrix u.ofLp).mulVec x.ofLp := by
  have hnorm : QFTModel.Ising3D.QuantumFieldTheory.radius u.ofLp ^ 2 = ‖u‖ ^ 2 := by
    rw [UniqueCFT.radius_sq_eq_dotProduct, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  have inner : ⟪u, x⟫_ℝ = u.ofLp ⬝ᵥ x.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [reflection_apply, hnorm, ← inner, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, two_smul ℕ]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    RCLike.ofReal_real_eq_id, id_eq]
  funext i
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem orthogonal_isometry {Q : Tensor} (ho : Q.transpose * Q = 1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ x : E, (U x).ofLp = Q.mulVec x.ofLp := by
  have h (x y : E) : ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    apply PiLp.ext
    intro i
    change (Q.transpose.mulVec (Q.mulVec y.ofLp)) i = y.ofLp i
    rw [Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]
  exact ⟨(Q.toEuclideanLin.isometryOfInner h).toLinearIsometryEquiv rfl, fun x => rfl⟩

private theorem isometry_similar (ht : Translates G) (hi : Inverts G Δ) (U : E ≃ₗᵢ[ℝ] E) :
    ∃ R : Tensor, R.transpose * R = 1 ∧ Similar G Δ R 1 ∧
      ∀ x : E, (U x).ofLp = R.mulVec x.ofLp := by
  obtain ⟨l, hl, rfl⟩ := U.reflections_generate_dim
  clear hl
  induction l with
  | nil => exact ⟨1, by simp, Similar.identity, fun x => (Matrix.one_mulVec x.ofLp).symm⟩
  | cons u l ih =>
    obtain ⟨R, ho, hs, he⟩ := ih
    have hu : (inversionMatrix u.ofLp).transpose * inversionMatrix u.ofLp = 1 := by
      by_cases h : u.ofLp = 0
      · simp [h, inversionMatrix]
      · exact reflection_orthogonal h
    refine ⟨inversionMatrix u.ofLp * R, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (inversionMatrix u.ofLp).transpose,
        hu, Matrix.one_mul, ho]
    · simpa only [mul_one] using (unit_reflection ht hi u.ofLp).mul hs one_pos one_pos ho
    · intro x
      rw [List.map_cons, List.prod_cons]
      change ((ℝ ∙ u)ᗮ.reflection ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x)).ofLp = _
      rw [ofLp_reflection, he, Matrix.mulVec_mulVec]

/-- The dimension-three reflection factorization gives every orthogonal matrix. -/
theorem orthogonal (ht : Translates G) (hi : Inverts G Δ)
    {Q : Tensor} (ho : Q.transpose * Q = 1) : Similar G Δ Q 1 := by
  obtain ⟨U, hU⟩ := orthogonal_isometry ho
  obtain ⟨R, _, hs, hR⟩ := isometry_similar ht hi U
  have he : R = Q := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    exact (hR (WithLp.toLp 2 x)).symm.trans (hU (WithLp.toLp 2 x))
  exact he ▸ hs

theorem similarity (ht : Translates G) (hi : Inverts G Δ)
    {Q : Tensor} (ho : Q.transpose * Q = 1) {r : ℝ} (hr : 0 < r) :
    Similar G Δ Q r := by
  simpa only [Matrix.one_mul, mul_one] using
    (dilation ht hi hr).mul (orthogonal ht hi ho) hr one_pos ho

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
