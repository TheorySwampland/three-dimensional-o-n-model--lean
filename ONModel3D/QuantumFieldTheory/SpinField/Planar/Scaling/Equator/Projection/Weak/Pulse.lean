module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Weak.Graph
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bounded self-adjoint pulses from weak commutation

Regularize one fixed graph by its block partial sums. The same
sequence and the same choice of rate work on every common-domain
vector. Only the derivative at zero is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular.Block Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {i : Fin 2} {f : RealTest}
    {D : Set (Point 2)}

theorem Weak.approximate (hw : Weak J M i f) (hr : J.IsRegular) :
    ∃ B : ℕ → E →L[ℂ] E, (∀ n, B n ∈ M ∧ IsSelfAdjoint (B n)) ∧
      ∀ v : J.domain, Tendsto (fun n => B n v.val) atTop (𝓝 (field J i f v).val) := by
  let G := Weak.graph J M i f
  let A := partialSum G
  refine ⟨fun n => (1 / 2 : ℂ) • (A n + star (A n)), fun n => ?_, fun v => ?_⟩
  · have hm : A n ∈ M := Weak.partial_mem _
    exact ⟨M.toStarSubalgebra.smul_mem (add_mem hm (star_mem hm)) _,
      by simp [IsSelfAdjoint, add_comm]⟩
  · let y := (field J i f v).val
    have ht : Tendsto (fun n => A n v.val) atTop (𝓝 y) := by
      have h := (second_decay G (hw.vertical hr) y).const_sub y
      rw [sub_zero] at h
      exact h.congr fun n => (partial_eval G (Weak.field_mem v) n).symm
    have hs : Tendsto (fun n => star (A n) v.val) atTop (𝓝 y) := by
      have h := (first_decay G (Weak.horizontal hr) y).const_sub y
      rw [sub_zero] at h
      exact h.congr fun n => (partial_star_eval G (hw.field_perp v) n).symm
    have h := (ht.add hs).const_smul (1/2 : ℂ)
    rw [← two_smul ℂ y, ← mul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul] at h
    change Tendsto (fun n => (1 / 2 : ℂ) • (A n v.val + star (A n) v.val)) atTop (𝓝 y)
    rw [one_div]
    exact h

theorem Pulses.of_weak (hr : J.IsRegular) (h : ∀ i f, Inside D f → Weak J M i f) :
    Pulses J M D := by
  intro i f hf
  obtain ⟨B, hb, ht⟩ := (h i f hf).approximate hr
  let k (t : ℝ) : ℕ := ⌊‖t‖⁻¹⌋₊
  have hk : Tendsto k (𝓝[≠] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero
  let A := fun t : ℝ => (t : ℂ) • B (k t)
  refine ⟨A, fun t => ⟨M.toStarSubalgebra.smul_mem (hb _).1 _, ?_⟩, fun v => ?_⟩
  · unfold A
    rw [IsSelfAdjoint, star_smul, (hb _).2.star_eq]
    simp
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    refine ((ht v).comp hk).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simp only [A, zero_add, zero_smul, zero_apply,
      sub_zero, smul_apply, Complex.coe_smul, inv_smul_smul₀ (show t ≠ 0 from ht'),
      Function.comp_apply]

theorem Pulses.weak (hp : Pulses J M D) (i : Fin 2) (hf : Inside D f) :
    Weak J M i f := by
  intro B hb u v
  obtain ⟨A, ha, hd⟩ := hp i f hf
  have he (t : ℝ) : ⟪B u.val, A t v.val⟫_ℂ = ⟪B (A t u.val), v.val⟫_ℂ := by
    rw [← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (ha t).2).apply_clm,
      ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hb _ (ha t).1]
    rfl
  have hl := HasDerivAt.inner ℂ (hasDerivAt_const (0 : ℝ) (B u.val)) (hd v)
  have hr := HasDerivAt.inner ℂ ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd u))
    (hasDerivAt_const (0 : ℝ) v.val)
  simp only [he, inner_zero_left, inner_zero_right, add_zero, zero_add] at hl hr
  exact hl.unique hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
