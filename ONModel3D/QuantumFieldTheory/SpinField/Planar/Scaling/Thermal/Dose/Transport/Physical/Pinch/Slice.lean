module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Slice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Slice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Tensor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! One finite projection on the first factor of a split nearly fixes any finite family of
vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
open Splitting
open Filter Set UniformSpace Complex
open scoped Topology InnerProductSpace TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem finite_support (z : E ⊗[ℂ] E) : ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧
    ∀ A : E →L[ℂ] E, (∀ x ∈ V, A x = x) → rep A 1 (z : Product E) = z := by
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

omit [CompleteSpace E] in
private theorem family_projection {m : ℕ} (w : Fin m → Product E) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (b : Fin n → E), Orthonormal ℂ b ∧ ∀ j, ‖w j - rep (spanProjection b) 1 (w j)‖ ≤ η := by
  have hz (j : Fin m) : ∃ z : E ⊗[ℂ] E, ‖w j - (z : Product E)‖ ≤ η / 2 := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
      (Completion.denseRange_coe (α := E ⊗[ℂ] E) (w j)) (η / 2) (half_pos hη)
    exact ⟨z, by rw [← dist_eq_norm]; exact hz.le⟩
  choose z hz using hz
  choose V hV hv using fun j => finite_support (z j)
  have : FiniteDimensional ℂ (⨆ j, V j : Submodule ℂ E) := Submodule.finiteDimensional_iSup V
  let b := stdOrthonormalBasis ℂ (⨆ j, V j : Submodule ℂ E)
  have ho : Orthonormal ℂ fun k => (b k : E) := b.orthonormal.comp_linearIsometry (⨆ j, V j : Submodule ℂ E).subtypeₗᵢ
  refine ⟨_, fun k => (b k : E), ho, fun j => ?_⟩
  let P := spanProjection fun k => (b k : E)
  have hf : rep P 1 (z j : Product E) = z j := hv j P fun x hx => by
    have he := congrArg Subtype.val (b.sum_repr ⟨x, Submodule.mem_iSup_of_mem j hx⟩)
    rw [spanProjection_apply]
    simpa only [b.repr_apply_apply, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using he
  have hn : ‖rep P 1 (w j - z j)‖ ≤ ‖w j - z j‖ := by
    refine ((rep P 1).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (Borchers.rep_norm_le P 1).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ContinuousLinearMap.norm_id_le).trans (span_norm ho))
  have he : w j - rep P 1 (w j) = (w j - z j) - rep P 1 (w j - z j) := by
    rw [map_sub, hf]
    abel
  change ‖w j - rep P 1 (w j)‖ ≤ η
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [hz j])

/-- The two factors seen on the original space. The operator Q commutes with
everything acting on the second factor, the coefficients with everything
acting on the first. -/
theorem split_family (e : E ≃ₗᵢ[ℂ] Product E) {Ω : E} (hΩ : ‖Ω‖ = 1) {m : ℕ} (ξ : Fin m → E) {η : ℝ} (hη : 0 < η) :
    ∃ (Q : E →L[ℂ] E) (n : ℕ) (f : Fin n → E), ‖Q‖ ≤ 1 ∧ star Q = Q ∧ Q * Q = Q ∧
      (∀ j, ‖ξ j - Q (ξ j)‖ ≤ η) ∧
      (∀ Y : E →L[ℂ] E, (∃ b, ∀ x, e (Y x) = rep 1 b (e x)) → Q * Y = Y * Q) ∧
      ∀ w, ∃ Z : Fin n → E →L[ℂ] E, Q w = ∑ k, Z k (f k) ∧ ∀ k, ‖Z k‖ ≤ ‖w‖ ∧
        ∀ X : E →L[ℂ] E, (∃ a, ∀ x, e (X x) = rep a 1 (e x)) → Z k * X = X * Z k := by
  obtain ⟨n, b, hb, hw⟩ := family_projection (fun j => e (ξ j)) hη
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
  · intro j
    rw [← e.norm_map, map_sub, pull_apply]
    exact hw j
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
