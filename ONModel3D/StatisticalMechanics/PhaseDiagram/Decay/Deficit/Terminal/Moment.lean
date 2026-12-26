module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Frequency
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Appell

/-! From the fixed-position moment estimate to the moment of a square sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℕ}

theorem one_le_half (hq : 2 ≤ q) : (1:ℝ≥0∞) ≤ q / 2 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)),one_mul]
  exact_mod_cast hq

theorem lp_square (hq : 2 ≤ q) (f : Ω → ℝ)
    (hf : AEStronglyMeasurable (fun x => f x ^ 2) μ) :
    lpNorm (fun x => f x ^ 2) ((q:ℝ≥0∞) / 2) μ =
      ((∫ x, |f x| ^ q ∂μ) ^ (1/(q:ℝ))) ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (one_pos.trans_le (one_le_half hq)).ne'
    (ENNReal.div_lt_top (by simp) (by norm_num)).ne hf, ENNReal.toReal_div]
  have e (x : Ω) : ‖f x ^ 2‖ ^ ((q:ℝ≥0∞).toReal / 2) = |f x| ^ q := by
    rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast_mul (abs_nonneg _)]
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => by positivity)]
  simp only [ENNReal.toReal_ofNat, e]
  congr 1
  simp [div_eq_inv_mul]

theorem square_moment_le {ι : Type} {s : Finset ι} {X : ι → Ω → ℝ}
    (hq : 2 ≤ q) (hX : ∀ i ∈ s, MemLp (X i) q μ) :
    (∫ x, Real.sqrt (∑ i ∈ s, X i x ^ 2) ^ q ∂μ) ^ (1/(q:ℝ)) ≤
      Real.sqrt (∑ i ∈ s, ((∫ x, |X i x| ^ q ∂μ) ^ (1/(q:ℝ))) ^ 2) := by
  let f := fun i x => X i x ^ 2
  let F := fun x => Real.sqrt (∑ i ∈ s, X i x ^ 2)
  have hf (i) (hi : i ∈ s) : MemLp (f i) ((q:ℝ≥0∞) / 2) μ := by
    simpa [f,Real.norm_eq_abs,sq_abs] using (hX i hi).norm_rpow_div 2
  have hs : (∑ i ∈ s, f i) = fun x => F x ^ 2 := by
    ext x
    simp only [Finset.sum_apply]
    exact (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hF : AEStronglyMeasurable (fun x => F x ^ 2) μ := hs ▸ (memLp_finsetSum' s hf).aestronglyMeasurable
  have hel := lpNorm_sum_le hf (one_le_half hq)
  rw [hs, lp_square hq F hF] at hel
  have ha (x) : |F x| = F x := abs_of_nonneg (Real.sqrt_nonneg _)
  simp_rw [ha] at hel
  refine Real.le_sqrt_of_sq_le (hel.trans_eq (sum_congr rfl fun i hi => ?_))
  exact lp_square hq (X i) (hf i hi).aestronglyMeasurable

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem FinePoint.coarse (h : FinePoint i j ν) : FineCoarse i j ν := by
  obtain ⟨c,hc,k₀,η₁,hη₁,h⟩ := h
  refine ⟨c,hc,k₀,η₁,hη₁,fun η hη hη' C₀ b k hk q hq => ?_⟩
  obtain ⟨B,C,hC,R₀,h⟩ := h η hη hη' C₀ b k hk q hq
  refine ⟨B,C,hC,R₀,fun R hR hrec g hg hg' p o r hr D d H hH hH' => ?_⟩
  refine le_trans ?_ (h R hR hrec g hg hg' p o r hr D d H hH hH')
  refine square_moment_le hq (fun y _ => ?_)
  unfold rows
  refine memLp_finsetSum _ fun x _ => MemLp.const_mul ?_ _
  exact MemLp.condExp (by exact_mod_cast (show 1 ≤ q by omega))
    ((Mirror.appell_continuous x).memLp_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
