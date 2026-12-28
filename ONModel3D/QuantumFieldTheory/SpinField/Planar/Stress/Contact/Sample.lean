module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition

/-! Compact support gives a finite lattice sum at each spacing, including for
overlapping magnetic windows. The two cubic projections preserve the test class. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace ContDiff

/-- The same sampling bound applies to spin and tensor windows. -/
theorem finite_position_support (a : Spacing) {E : Type*} [Zero E] {f : Point 2 → E}
    (hf : HasCompactSupport f) : {x : Site | f (position a x) ≠ 0}.Finite := by
  obtain ⟨M, _, hM⟩ := hf.isBounded.exists_pos_norm_le
  refine (box ⌈M / a.val⌉₊).finite_toSet.subset ?_
  intro x hx
  have h := hM _ (subset_tsupport f (Function.mem_support.mpr hx))
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (norm_le_pi_norm (position a x) i).trans h
  rw [position, Real.norm_eq_abs, abs_mul, abs_of_pos a.property] at hi
  rw [Finset.mem_Icc]
  exact_mod_cast abs_le.mp (((le_div_iff₀' a.property).mpr hi).trans (Nat.le_ceil _))

/-- The raw field evaluated on a compact test is a continuous function of
the spins. The sum and the field use the same factor of cell volume. -/
theorem continuous_raw_compact {S : LatticeFamily} (hS : IsRawField S) (a : Spacing)
    {f : SpinTest 2} (hf : HasCompactSupport ⇑f) :
    Continuous (fun σ => S a σ f) := by
  classical
  let s := (finite_position_support a hf).toFinset
  have he (σ : SpinConfiguration 2) :
      S a σ f = ∑ x ∈ s, a.val ^ 3 * ⟪f (position a x), (σ x).val⟫_ℝ := by
    have hs : HasSum (fun x => a.val ^ 3 * ⟪f (position a x), (σ x).val⟫_ℝ)
        (S a σ f) := by
      unfold position
      simpa only [mul_one] using (hS a).2 σ f
    refine hs.unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
    have hz : f (position a x) = 0 := by
      by_contra hn
      exact hx ((finite_position_support a hf).mem_toFinset.mpr hn)
    rw [hz, inner_zero_left, mul_zero]
  simp only [he]
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x)))

/-- Projection onto either cubic type preserves smoothness, symmetry and
compact support. -/
theorem isWindow_component {A : Point 2 → Tensor} (hA : IsWindow A) (c : Part) :
    IsWindow (fun x => component (A x) c) := by
  have hd : IsWindow (fun x => Matrix.diagonal (A x).diag) := by
    refine ⟨hA.1.comp_left (g := fun M : Tensor => Matrix.diagonal M.diag) (by simp),
      fun _ => Matrix.isSymm_diagonal _, ?_⟩
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply]
      exact hA.2.2 i i
    · simp only [Matrix.diagonal_apply_ne _ hij]
      exact contDiff_const
  cases c with
  | diagonal => exact hd
  | shear =>
    exact ⟨hA.1.sub hd.1, fun x => (hA.2.1 x).sub (hd.2.1 x),
      fun i j => (hA.2.2 i j).sub (hd.2.2 i j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
