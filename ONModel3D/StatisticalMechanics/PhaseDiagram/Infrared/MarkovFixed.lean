module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Markov
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! The lazy walk is a positive self-adjoint contraction. Its Dirichlet
form vanishes exactly on observables fixed by the translation generators,
which therefore remain fixed under every integer displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem inner_shiftL2 (hi : IsTranslationInvariant μ) (a : Site) (f g : Lp ℝ 2 μ.toMeasure) :
    ⟪shiftL2 hi a f,g⟫_ℝ = ⟪f,shiftL2 hi (-a) g⟫_ℝ := by
  have h := (shiftL2 hi a).inner_map_map f (shiftL2 hi (-a) g)
  rwa [← shiftL2_add,add_neg_cancel,shiftL2_zero] at h

theorem markov_symmetric (hi : IsTranslationInvariant μ) (f g : Lp ℝ 2 μ.toMeasure) :
    ⟪markov hi f,g⟫_ℝ = ⟪f,markov hi g⟫_ℝ := by
  simp only [markov_apply,inner_add_left,real_inner_smul_left,sum_inner,inner_shiftL2,
    neg_neg,inner_add_right,inner_smul_right,inner_sum]
  exact congrArg (fun t : ℝ => (1/2 : ℝ) * ⟪f,g⟫_ℝ + (1/12 : ℝ) * t)
    (Finset.sum_congr rfl fun _ _ => add_comm _ _)

theorem markov_contraction (hi : IsTranslationInvariant μ) (f : Lp ℝ 2 μ.toMeasure) :
    ‖markov hi f‖ ≤ ‖f‖ := by
  have h : ‖∑ i : Fin 3, (shiftL2 hi (step i) f + shiftL2 hi (-step i) f)‖ ≤
      ∑ _ : Fin 3, (‖f‖ + ‖f‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (norm_add_le _ _).trans (by rw [LinearIsometry.norm_map,LinearIsometry.norm_map])
  rw [markov_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/12)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith

theorem norm_markov_le (hi : IsTranslationInvariant μ) : ‖markov hi‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact markov_contraction hi f

private theorem inner_markov (hi : IsTranslationInvariant μ) (f : Lp ℝ 2 μ.toMeasure) :
    ⟪f,markov hi f⟫_ℝ = (1/2 : ℝ) * ‖f‖ ^ 2 +
      (1/6 : ℝ) * ∑ i : Fin 3, ⟪shiftL2 hi (step i) f,f⟫_ℝ := by
  have h (i : Fin 3) : ⟪f,shiftL2 hi (step i) f + shiftL2 hi (-step i) f⟫_ℝ =
      2 * ⟪shiftL2 hi (step i) f,f⟫_ℝ := by
    rw [inner_add_right,← inner_shiftL2,two_mul]
    exact congrArg (· + ⟪shiftL2 hi (step i) f,f⟫_ℝ) (real_inner_comm _ _)
  rw [markov_apply,inner_add_right,inner_smul_right,inner_smul_right,
    real_inner_self_eq_norm_sq,inner_sum]
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

theorem inner_markov_nonneg (hi : IsTranslationInvariant μ) (f : Lp ℝ 2 μ.toMeasure) :
    0 ≤ ⟪f,markov hi f⟫_ℝ := by
  have h : 0 ≤ ∑ i : Fin 3, ‖shiftL2 hi (step i) f + f‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [norm_add_sq_real,LinearIsometry.norm_map,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum] at h
  rw [inner_markov]
  linarith

theorem markov_isPositive (hi : IsTranslationInvariant μ) : (markov hi).IsPositive := by
  refine ⟨markov_symmetric hi,fun f => ?_⟩
  change 0 ≤ ⟪markov hi f,f⟫_ℝ
  rw [markov_symmetric]
  exact inner_markov_nonneg hi f

theorem markov_isSelfAdjoint (hi : IsTranslationInvariant μ) : IsSelfAdjoint (markov hi) :=
  (markov_isPositive hi).isSelfAdjoint

theorem markov_energy (hi : IsTranslationInvariant μ) (f : Lp ℝ 2 μ.toMeasure) :
    ∑ i : Fin 3, ‖shiftL2 hi (step i) f - f‖ ^ 2 =
      12 * (‖f‖ ^ 2 - ⟪f,markov hi f⟫_ℝ) := by
  simp only [norm_sub_sq_real,LinearIsometry.norm_map,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    ← Finset.mul_sum,inner_markov]
  ring

theorem shiftL2_of_markov_fixed (hi : IsTranslationInvariant μ) {f : Lp ℝ 2 μ.toMeasure}
    (hf : markov hi f = f) (a : Site) : shiftL2 hi a f = f := by
  have h := markov_energy hi f
  rw [hf,real_inner_self_eq_norm_sq,sub_self,mul_zero] at h
  have hs (i : Fin 3) : shiftL2 hi (step i) f = f := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h
      i (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  let H : AddSubgroup Site :=
    { carrier := {b | shiftL2 hi b f = f}
      zero_mem' := shiftL2_zero hi f
      add_mem' := fun {b c} hb hc => by
        change shiftL2 hi (b+c) f = f
        rw [shiftL2_add,show shiftL2 hi c f = f from hc]
        exact hb
      neg_mem' := fun {b} hb => by
        have he := shiftL2_add hi (-b) b f
        rw [neg_add_cancel,shiftL2_zero,show shiftL2 hi b f = f from hb] at he
        exact he.symm }
  change a ∈ H
  rw [← Finset.univ_sum_single a]
  apply H.sum_mem
  intro i _
  have ht := H.zsmul_mem (show step i ∈ H from hs i) (a i)
  simpa only [step,← Pi.single_smul,zsmul_eq_mul,mul_one,Int.cast_id] using ht

theorem invariant_of_markov_fixed (hi : IsTranslationInvariant μ) {f : Lp ℝ 2 μ.toMeasure}
    (hf : markov hi f = f) (a : Site) : ∀ᵐ σ ∂μ.toMeasure, f (shift a σ) = f σ := by
  have h := coeFn_shiftL2 hi a f
  rw [shiftL2_of_markov_fixed hi hf a] at h
  exact h.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
