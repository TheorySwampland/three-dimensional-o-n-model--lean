module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Local
public import UniqueCFT.Geometry.Wedge.Conjugate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Tensor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A split of the space into two factors. A finite projection on the first
factor nearly fixes the vacuum, and every vector in its range is a bounded
combination of fixed vectors with coefficients acting on the second factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
open Splitting
open Filter Set UniformSpace Complex
open scoped Topology InnerProductSpace TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem slice_pair (u x y : E) : (second u).adjoint (pair x y) = ⟪u, x⟫_ℂ • y := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right, second_apply, inner_pair, inner_smul_right]

private theorem slice_norm {u : E} (hu : ‖u‖ = 1) (x : Product E) :
    ‖(second u).adjoint x‖ ≤ ‖x‖ := by
  have hn : ‖second u‖ ≤ 1 := (second u).opNorm_le_bound zero_le_one fun y => by
    rw [second_apply, norm_pair, hu]
  refine ((second u).adjoint.le_opNorm x).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

/-- The projection onto a finite orthonormal family. -/
noncomputable def spanProjection {n : ℕ} (b : Fin n → E) : E →L[ℂ] E :=
  ∑ k, (innerSL ℂ (b k)).smulRight (b k)

omit [CompleteSpace E] in
theorem spanProjection_apply {n : ℕ} (b : Fin n → E) (x : E) :
    spanProjection b x = ∑ k, ⟪b k, x⟫_ℂ • b k := by
  simp only [spanProjection, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

omit [CompleteSpace E] in
private theorem span_norm {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b) :
    ‖spanProjection b‖ ≤ 1 := by
  refine (spanProjection b).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul, spanProjection_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    @norm_sq_eq_re_inner ℂ, hb.inner_sum, map_sum]
  refine (Finset.sum_le_sum fun k _ => le_of_eq ?_).trans (hb.sum_inner_products_le (s := .univ) x)
  rw [← RCLike.ofReal_re (K := ℂ) (‖⟪b k, x⟫_ℂ‖ ^ 2), RCLike.ofReal_pow, ← RCLike.conj_mul]

omit [CompleteSpace E] in
private theorem finite_projection (w : Product E) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (b : Fin n → E), Orthonormal ℂ b ∧ ‖w - rep (spanProjection b) 1 w‖ ≤ η := by
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
    (Completion.denseRange_coe (α := E ⊗[ℂ] E) w) (η / 2) (half_pos hη)
  obtain ⟨V, hV, hv⟩ : ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ A : E →L[ℂ] E,
      (∀ x ∈ V, A x = x) → rep A 1 (z : Product E) = z := by
    clear hz
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨Submodule.span ℂ {x}, inferInstance, fun A hA => ?_⟩
      change rep A 1 (pair x y) = pair x y
      rw [rep_pair, hA x (Submodule.mem_span_singleton_self x), one_apply_eq_self]
    | add x y hx hy =>
      obtain ⟨V, hV, hx⟩ := hx
      obtain ⟨W, hW, hy⟩ := hy
      refine ⟨V ⊔ W, inferInstance, fun A hA => ?_⟩
      rw [Completion.coe_add, map_add, hx A fun v hv => hA v (Submodule.mem_sup_left hv),
        hy A fun v hv => hA v (Submodule.mem_sup_right hv)]
  let b := stdOrthonormalBasis ℂ V
  have ho : Orthonormal ℂ fun k => (b k : E) := b.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  refine ⟨_, fun k => (b k : E), ho, ?_⟩
  let P := spanProjection fun k => (b k : E)
  have hf : rep P 1 (z : Product E) = z := hv P fun x hx => by
    have he := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    rw [spanProjection_apply]
    simpa only [b.repr_apply_apply, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner]
      using he
  have hn : ‖rep P 1 (w - z)‖ ≤ ‖w - z‖ := by
    refine ((rep P 1).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (Borchers.rep_norm_le P 1).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le).trans (span_norm ho))
  have he : w - rep P 1 w = (w - z) - rep P 1 (w - z) := by
    rw [map_sub, hf]
    abel
  change ‖w - rep P 1 w‖ ≤ η
  rw [dist_eq_norm] at hz
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Rank-one operator on the second factor. -/
private noncomputable def fill (f x : E) : E →L[ℂ] E := (innerSL ℂ f).smulRight x

private theorem span_fill {n : ℕ} (b : Fin n → E) {f : E} (hf : ‖f‖ = 1) (w : Product E) :
    rep (spanProjection b) 1 w =
      ∑ k, rep 1 (fill f ((second (b k)).adjoint w)) (pair (b k) f) := by
  have hz (k : Fin n) (w : Product E) :
      rep 1 (fill f ((second (b k)).adjoint w)) (pair (b k) f) =
        second (b k) ((second (b k)).adjoint w) := by
    rw [rep_pair, one_apply_eq_self, second_apply, fill, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_self_eq_norm_sq_to_K, hf]
    norm_num
  simp only [hz]
  refine total_pair (P := fun w => rep (spanProjection b) 1 w =
    ∑ k, second (b k) ((second (b k)).adjoint w)) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun x y hx hy => ?_) (fun x y => ?_) w
  · simp only [map_add, hx, hy, Finset.sum_add_distrib]
  · rw [rep_pair, spanProjection_apply, one_apply_eq_self]
    simp only [slice_pair, map_smul, second_apply]
    change first y (∑ k, _) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, first_apply]

/-- An operator on the product seen on the original space. -/
private noncomputable def pull (e : E ≃ₗᵢ[ℂ] Product E) (T : Product E →L[ℂ] Product E) :
    E →L[ℂ] E :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.toContinuousLinearEquiv.toContinuousLinearMap)

omit [CompleteSpace E] in
private theorem pull_apply (e : E ≃ₗᵢ[ℂ] Product E) (T : Product E →L[ℂ] Product E) (x : E) :
    e (pull e T x) = T (e x) := e.apply_symm_apply _

omit [CompleteSpace E] in
private theorem pull_mul (e : E ≃ₗᵢ[ℂ] Product E) (T V : Product E →L[ℂ] Product E) :
    pull e T * pull e V = pull e (T * V) := by
  ext x
  apply e.injective
  change e (pull e T (pull e V x)) = _
  rw [pull_apply, pull_apply, pull_apply]
  rfl

omit [CompleteSpace E] in
private theorem pull_norm (e : E ≃ₗᵢ[ℂ] Product E) (T : Product E →L[ℂ] Product E) :
    ‖pull e T‖ ≤ ‖T‖ :=
  (pull e T).opNorm_le_bound (by positivity) fun x => by
    rw [← e.norm_map, pull_apply]
    exact (T.le_opNorm _).trans_eq (by rw [e.norm_map])

private theorem span_symmetric {n : ℕ} (b : Fin n → E) :
    star (spanProjection b) = spanProjection b := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun x y => ?_) |>.symm
  rw [spanProjection_apply, spanProjection_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

omit [CompleteSpace E] in
private theorem span_square {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℂ b) :
    spanProjection b * spanProjection b = spanProjection b := by
  ext x
  change spanProjection b (spanProjection b x) = _
  rw [spanProjection_apply b x, spanProjection_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hb.inner_right_fintype]

/-- The two factors seen on the original space. The operator Q commutes with
everything acting on the second factor, the coefficients with everything
acting on the first. -/
theorem split_approximation (e : E ≃ₗᵢ[ℂ] Product E) {Ω : E} (hΩ : ‖Ω‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ (Q : E →L[ℂ] E) (n : ℕ) (f : Fin n → E), ‖Q‖ ≤ 1 ∧ star Q = Q ∧ Q * Q = Q ∧
      ‖Ω - Q Ω‖ ≤ η ∧
      (∀ Y : E →L[ℂ] E, (∃ b, ∀ x, e (Y x) = rep 1 b (e x)) → Q * Y = Y * Q) ∧
      ∀ w, ∃ Z : Fin n → E →L[ℂ] E, Q w = ∑ k, Z k (f k) ∧ ∀ k, ‖Z k‖ ≤ ‖w‖ ∧
        ∀ X : E →L[ℂ] E, (∃ a, ∀ x, e (X x) = rep a 1 (e x)) → Z k * X = X * Z k := by
  obtain ⟨n, b, hb, hw⟩ := finite_projection (e Ω) hη
  have hr (Y : E →L[ℂ] E) (T : Product E →L[ℂ] Product E) (h : ∀ x, e (Y x) = T (e x)) :
      Y = pull e T := by
    ext x
    exact e.injective ((h x).trans (pull_apply e T x).symm)
  refine ⟨pull e (rep (spanProjection b) 1), n, fun k => e.symm (pair (b k) Ω), ?_, ?_, ?_, ?_,
    fun Y ⟨c, hY⟩ => ?_, fun w => ?_⟩
  · exact (pull_norm _ _).trans ((Borchers.rep_norm_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans (span_norm hb)))
  · have hs : star (rep (spanProjection b) (1 : E →L[ℂ] E)) = rep (spanProjection b) 1 := by
      rw [rep_star, span_symmetric, star_one]
    rw [ContinuousLinearMap.star_eq_adjoint] at hs ⊢
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun x y => ?_) |>.symm
    rw [← e.inner_map_map, ← e.inner_map_map x, pull_apply, pull_apply,
      ← ContinuousLinearMap.adjoint_inner_right, hs]
  · rw [pull_mul, rep_mul, span_square hb, one_mul]
  · rw [← e.norm_map, map_sub, pull_apply]
    exact hw
  · rw [hr Y _ hY, pull_mul, pull_mul, rep_mul, rep_mul, mul_one, one_mul, one_mul, mul_one]
  · refine ⟨fun k => pull e (rep 1 (fill Ω ((second (b k)).adjoint (e w)))), ?_, fun k => ⟨?_, ?_⟩⟩
    · apply e.injective
      rw [pull_apply, map_sum, span_fill b hΩ]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pull_apply, e.apply_symm_apply]
    · refine (pull_norm _ _).trans ((Borchers.rep_norm_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_))
      rw [fill, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, hΩ, one_mul]
      exact (slice_norm (hb.1 k) _).trans_eq (e.norm_map w)
    · rintro X ⟨a, hX⟩
      rw [hr X _ hX, pull_mul, pull_mul, rep_mul, rep_mul, mul_one, one_mul, one_mul, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
