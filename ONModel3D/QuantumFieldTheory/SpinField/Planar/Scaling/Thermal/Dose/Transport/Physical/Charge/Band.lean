module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith

/-! A compact symmetric operator has finitely many levels below each energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Selection.Threshold (level band)
open Module.End Filter Set
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E →L[ℝ] E}

/-- Only finitely many energies below a given one are occupied. -/
private theorem occupied_finite (hT : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T) (Λ : ℝ) :
    {d : ℝ | d ≤ Λ ∧ level T d ≠ ⊥}.Finite := by
  by_contra hinf
  let s := {d : ℝ | d ≤ Λ ∧ level T d ≠ ⊥}
  have hs : s.Infinite := hinf
  let f := hs.natEmbedding
  have hv (n : ℕ) : ∃ v ∈ level T (f n).val, ‖v‖ = 1 := by
    obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).mp (f n).property.2
    refine ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  choose v hv hv₁ using hv
  have he (n : ℕ) : T (v n) = Real.exp (-(f n).val) • v n := mem_eigenspace_iff.mp (hv n)
  have ho {m n : ℕ} (h : m ≠ n) : ⟪v m, v n⟫_ℝ = 0 := by
    have h₁ : ⟪T (v m), v n⟫_ℝ = ⟪v m, T (v n)⟫_ℝ := hT (v m) (v n)
    rw [he, he, real_inner_smul_left, real_inner_smul_right, ← sub_eq_zero, ← sub_mul] at h₁
    refine (mul_eq_zero.mp h₁).resolve_left fun h₂ => h (f.injective (Subtype.ext ?_))
    exact neg_injective (Real.exp_injective (sub_eq_zero.mp h₂))
  obtain ⟨y, -, φ, hφ, hy⟩ := (hc.isCompact_closure_image_closedBall 1).tendsto_subseq (x := fun n => T (v n))
    (fun n => subset_closure ⟨v n, by simp [hv₁], rfl⟩)
  have hcau := hy.cauchySeq
  rw [Metric.cauchySeq_iff'] at hcau
  obtain ⟨n, hn⟩ := hcau (Real.exp (-Λ)) (Real.exp_pos _)
  have h₁ := hn (n + 1) (Nat.le_succ n)
  change dist (T (v (φ (n+1)))) (T (v (φ n))) < _ at h₁
  rw [dist_eq_norm] at h₁
  have hne : φ (n+1) ≠ φ n := (hφ n.lt_succ_self).ne'
  have h₂ : ⟪T (v (φ (n+1))), T (v (φ n))⟫_ℝ = 0 := by
    rw [he, he, real_inner_smul_left, real_inner_smul_right, ho hne, mul_zero, mul_zero]
  have h₃ := norm_sub_sq_real (T (v (φ (n+1)))) (T (v (φ n)))
  have h₄ : Real.exp (-Λ) ≤ ‖T (v (φ (n+1)))‖ := by
    rw [he, norm_smul, hv₁, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_neg (f _).property.1)
  rw [h₂] at h₃
  have h₅ := pow_le_pow_left₀ (Real.exp_pos _).le h₄ 2
  have h₆ := pow_lt_pow_left₀ h₁ (norm_nonneg _) two_ne_zero
  linarith [sq_nonneg ‖T (v (φ n))‖]

/-- The span of the levels below an energy has finite dimension. -/
theorem band_finite [CompleteSpace E] (hT : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T) (Λ : ℝ) :
    FiniteDimensional ℝ (band T Λ) := by
  classical
  have hs := occupied_finite hT hc Λ
  have hl (d : ℝ) : FiniteDimensional ℝ (level T d) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hc _ (Real.exp_pos _).ne'
  have hle : band T Λ ≤ hs.toFinset.sup (level T) := by
    refine iSup_le fun d => ?_
    by_cases h : level T d.val = ⊥
    · rw [h]
      exact bot_le
    · exact Finset.le_sup (f := level T) (hs.mem_toFinset.mpr ⟨d.property, h⟩)
  have : FiniteDimensional ℝ (hs.toFinset.sup (level T) : Submodule ℝ E) := Submodule.finiteDimensional_finset_sup _ _
  exact Submodule.finiteDimensional_of_le hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
