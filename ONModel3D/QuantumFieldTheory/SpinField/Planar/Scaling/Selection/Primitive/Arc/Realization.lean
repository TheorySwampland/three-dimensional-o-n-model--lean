module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Arc.Linear

/-! Realize the corrected force on the original finite-dimensional space.
Equality of constant coefficients of the multipliers preserves the first
jet of the force, even with a nonisolated zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open IsLocalRing MvPowerSeries Module UniqueCFT.Rigidity UniqueCFT.Rigidity.Arc UniqueCFT.Rigidity.Approx

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : ι → MvPowerSeries ι ℂ} {h : κ → (ι → ℝ) → ℝ}

/-- A real coefficient decomposition can be used even if the ideal was
computed after complexification. -/
theorem factor_of_real_force (hreal : ∀ i d, (coeff d (F i)).im = 0)
    (hgen : ∀ x, Dependent F x → x ∈ Ideal.span (Set.range fun k => scalar (h k))) :
    ∃ U : ι → κ → MvPowerSeries ι ℂ, (∀ i, F i = ∑ k, U i k * scalar (h k)) ∧
      ∀ i k, (constantCoeff (U i k)).im = 0 := by
  have he (i : ι) : F i ∈ Ideal.span (Set.range fun k => scalar (h k)) := by
    apply hgen
    refine ⟨0,?_⟩
    rw [pow_zero,mul_one,pow_one]
    exact Ideal.subset_span (Set.mem_range_self i)
  choose Y hY using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (he i)
  refine ⟨fun i k => realSeries (Y i k),?_,fun i k => by rw [constant_realSeries,Complex.ofReal_im]⟩
  intro i
  have hf : realSeries (F i) = F i := by
    ext d
    rw [coeff_realSeries]
    simpa only [hreal i d,Complex.ofReal_zero,zero_mul,add_zero] using
      Complex.re_add_im (coeff d (F i))
  rw [← hf,← hY i,map_sum]
  exact Finset.sum_congr rfl fun k _ => realSeries_mul _ _ (coeff_scalar_im (h k))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) {f : E → E}

theorem realize_force (hh : ∀ k, AnalyticAt ℝ (h k) 0)
    {W : ι → κ → MvPowerSeries ι ℂ} (hw : ∀ i k, Conv (W i k)) :
    ∃ f : E → E, AnalyticAt ℝ f 0 ∧
      ∀ i, scalar (residual b f i) = ∑ k, realSeries (W i k) * scalar (h k) := by
  have hconv (i : ι) : Conv (∑ k, W i k * scalar (h k)) :=
    Conv.sum _ fun k _ => (hw i k).mul (conv_taylor (hh k))
  choose u hu hseries using fun i => realSeries_eval (hconv i)
  let v (x : ι → ℝ) (i : ι) := u i x
  have hv : AnalyticAt ℝ v 0 := analyticAt_pi_iff.mpr hu
  let f := b.equivFunL.symm ∘ v ∘ b.equivFunL
  refine ⟨f,(b.equivFunL.symm.toContinuousLinearMap.analyticAt _).comp
    (hv.comp_of_eq (b.equivFunL.toContinuousLinearMap.analyticAt _) (map_zero _)),?_⟩
  intro i
  have hi : residual b f i = u i := by
    funext x
    rw [Arc.residual,← Basis.equivFunL_apply]
    simp only [f,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hi,hseries,map_sum]
  exact Finset.sum_congr rfl fun k _ => realSeries_mul _ _ (coeff_scalar_im (h k))

variable {U V : ι → κ → MvPowerSeries ι ℂ}

theorem replacement_error
    (hF : ∀ i, F i = ∑ k, U i k * scalar (h k))
    (hv : ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (h k))
    (hc : ∀ i k, constantCoeff (V i k) = constantCoeff (U i k)) (i : ι) :
    F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range fun k => scalar (h k)) := by
  rw [hF,hv,← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro k _
  rw [← sub_mul]
  refine Ideal.mul_mem_mul ?_ (Ideal.subset_span (Set.mem_range_self k))
  change ¬ IsUnit (U i k - V i k)
  rw [isUnit_iff_constantCoeff,map_sub,hc,sub_self]
  exact not_isUnit_zero


private theorem flat_of_columns (hf : AnalyticAt ℝ f 0)
    (hu : ∀ i, constantCoeff (scalar (residual b f i)) = 0)
    (he : ∀ i j, constantCoeff (scalar (column b f i j)) = 0) :
    f 0 = 0 ∧ HasFDerivAt f (0 : E →L[ℝ] E) 0 := by
  constructor
  · apply b.equivFunL.injective
    funext i
    rw [map_zero,Basis.equivFunL_apply,Pi.zero_apply]
    simpa only [scalar_zero,Arc.residual,map_zero,Complex.ofReal_eq_zero] using hu i
  have hzero : fderiv ℝ f 0 = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    apply b.equivFunL.injective
    funext i
    change b.equivFunL (fderiv ℝ f 0 (b j)) i = b.equivFunL 0 i
    rw [map_zero,Basis.equivFunL_apply,Pi.zero_apply]
    simpa only [scalar_zero,column,map_zero,Complex.ofReal_eq_zero] using he i j
  rw [← hzero]
  exact hf.differentiableAt.hasFDerivAt

theorem flat_replacement [FiniteDimensional ℝ E]
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hint : ∀ k, Dependent F (scalar (h k)))
    (hF : ∀ i, F i = ∑ k, U i k * scalar (h k))
    (hf : AnalyticAt ℝ f 0)
    (hv : ∀ i, scalar (residual b f i) = ∑ k, V i k * scalar (h k))
    (hc : ∀ i k, constantCoeff (V i k) = constantCoeff (U i k)) :
    f 0 = 0 ∧ HasFDerivAt f (0 : E →L[ℝ] E) 0 := by
  have hm : Ideal.span (Set.range F) ≤ RingHom.ker constantCoeff := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  have hh (k : κ) : constantCoeff (scalar (h k)) = 0 := by
    obtain ⟨n,hn⟩ := hint k
    have hz : constantCoeff (scalar (h k) ^ (n+1)) = 0 := hm (Ideal.mul_le_left hn)
    rw [map_pow] at hz
    exact eq_zero_of_pow_eq_zero hz
  have hu (i : ι) : constantCoeff (scalar (residual b f i)) = 0 := by
    simp only [hv,map_sum,map_mul,hh,mul_zero,Finset.sum_const_zero]
  have he (i j : ι) : constantCoeff (scalar (column b f i j)) = 0 := by
    have ht := hd i j
    rw [hF] at ht
    rw [scalar_column b hf,hv]
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,map_add,map_mul,hh,hc,zero_mul,add_zero] at ht ⊢
    exact ht
  exact flat_of_columns b hf hu he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
