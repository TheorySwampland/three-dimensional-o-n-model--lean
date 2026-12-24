module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Decay
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Line
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Scale

/-! The low-momentum limit of the positive plane symbol. The normal averages
of the twist and spin symbols have the same Cauchy profile, so positivity
becomes one quadratic inequality between their coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open Filter MeasureTheory
open scoped InnerProductSpace Topology
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem tendsto_cosine_div (c : ℝ) :
    Tendsto (fun s : ℝ => s⁻¹ * (c * (1 - Real.cos s) / 2)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.hasDerivAt_cos 0).tendsto_slope_zero_right
  simp only [zero_add,Real.cos_zero,Real.sin_zero,neg_zero,smul_eq_mul] at h
  have hc := h.const_mul (-c / 2)
  rw [mul_zero] at hc
  refine hc.congr fun s => ?_
  ring

/-- The rotated mean is bounded by the geometric mean of the normal response
coefficient and the transverse spin amplitude. -/
theorem response_lower (hr : IsReflectionPositiveState ν.toMeasure)
    (hg : IsGibbsState β ν) (hT : T.adjoint = -T) {u : SpinSpace N}
    (hu : ⟪u,magnetization ν⟫_ℝ = 0) {F : Fin 3 → Fin 3 → Momentum → ℂ} {G : Momentum → ℂ}
    (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j))
    (hG : HasSymbol (spinKernel ν u u) 0 G) {C D ρ A : ℝ}
    (hC : ∀ i, ∀ k ∈ zone, k ≠ 0 → ‖F i i k‖ ≤ C)
    (hD : ∀ k ∈ zone, k ≠ 0 → momentumSq k * ‖G k‖ ≤ D)
    (hρ : Tendsto (fun k => F 0 0 k - (ρ * (1 - k 0 * k 0 / momentumSq k) : ℝ)) (𝓝[≠] 0) (𝓝 0))
    (hA : Tendsto (fun k => momentumSq k * G k) (𝓝[≠] 0) (𝓝 (A : ℂ))) (hp : 0 < A) :
    ⟪u,T (magnetization ν)⟫_ℝ ^ 2 ≤ ρ * A := by
  set a := ⟪u,T (magnetization ν)⟫_ℝ
  have hq (q : ℝ) : (1 + q ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 := tendsto_scale (Ψ := fun s t => (((1 + Real.cos t) / 2 : ℝ) : ℂ) * F 0 0 (line s t))
    (D := 4 * C) (κ := ρ)
    (fun s hs => (by fun_prop : Continuous fun t : ℝ =>
      (((1 + Real.cos t) / 2 : ℝ) : ℂ)).continuousOn.mul (continuousOn_line (hF 0 0).2.1 hs))
    (fun s hs t ht => by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (normal_decay hr.stationary hg hT hF hC hs ht)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_weight t))
    (fun q => by
      have hs := hρ.comp (tendsto_line q)
      have hv : Tendsto (fun s : ℝ => F 0 0 (line s (s * q))) (𝓝[>] 0)
          (𝓝 ((ρ * (1 + q ^ 2)⁻¹ : ℝ) : ℂ)) := by
        refine (zero_add ((ρ * (1 + q ^ 2)⁻¹ : ℝ) : ℂ) ▸ hs.add_const _).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have h0 : s ≠ 0 := ne_of_gt hs
        have he : 1 - line s (s * q) 0 * line s (s * q) 0 / momentumSq (line s (s * q)) =
            (1 + q ^ 2)⁻¹ := by
          rw [momentumSq_line]
          change 1 - s * q * (s * q) / (s ^ 2 + (s * q) ^ 2) = _
          have hd : s ^ 2 + (s * q) ^ 2 = s ^ 2 * (1 + q ^ 2) := by ring
          rw [hd]
          have := hq q
          field_simp
          ring
        simp only [Function.comp_apply,he,sub_add_cancel]
      have hw : Tendsto (fun s : ℝ => (((1 + Real.cos (s * q)) / 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous fun s : ℝ => (((1 + Real.cos (s * q)) / 2 : ℝ) : ℂ) := by fun_prop
        have h := hc.tendsto 0
        simp only [zero_mul,Real.cos_zero,one_add_one_eq_two,ne_eq,OfNat.ofNat_ne_zero,
          not_false_eq_true,div_self,Complex.ofReal_one] at h
        exact h.mono_left nhdsWithin_le_nhds
      simpa only [one_mul] using hw.mul hv)
  have h2 := tendsto_scale (Ψ := fun s t => ((s ^ 2 : ℝ) : ℂ) * G (line s t)) (D := D) (κ := A)
    (fun s hs => continuousOn_const.mul (continuousOn_line hG.2.1 hs))
    (fun s hs t ht => by
      have hb := hD _ (interior_subset (line_mem hs ht).1) (line_mem hs ht).2
      rw [momentumSq_line] at hb
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg s),mul_left_comm,mul_comm D]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg s))
    (fun q => by
      have hs := (hA.comp (tendsto_line q)).mul_const (((1 + q ^ 2)⁻¹ : ℝ) : ℂ)
      rw [← Complex.ofReal_mul] at hs
      refine hs.congr fun s => ?_
      rw [Function.comp_apply,momentumSq_line]
      have hc : (s ^ 2 + (s * q) ^ 2) * (1 + q ^ 2)⁻¹ = s ^ 2 := by
        rw [show s ^ 2 + (s * q) ^ 2 = s ^ 2 * (1 + q ^ 2) by ring,mul_assoc,
          mul_inv_cancel₀ (hq q),mul_one]
      rw [mul_right_comm,← Complex.ofReal_mul,hc])
  let l := a / A
  have hlim := (((Complex.continuous_re.tendsto _).comp h1).add
    (((tendsto_cosine_div (contact β ν T T 1)).sub_const (l * a)).const_mul (2 * Real.pi))).add
      (((Complex.continuous_re.tendsto _).comp h2).const_mul (l ^ 2))
  have hn := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with s hs
    have h := line_nonneg hr hg hT hu (s * l) (hF 0 0) hG (hC 0) hD hs
    have h3 := mul_nonneg (inv_nonneg.mpr hs.1.le) h
    refine h3.trans_eq ?_
    simp only [Function.comp_apply,Complex.smul_re,smul_eq_mul]
    rw [integral_const_mul,integral_const_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    have h0 := hs.1.ne'
    rw [show ⟪u,T (magnetization ν)⟫_ℝ = a from rfl]
    field_simp)
  simp only [Complex.ofReal_re] at hn
  have hv : ρ * Real.pi + 2 * Real.pi * (0 - l * a) + l ^ 2 * (A * Real.pi) =
      (ρ * A - a ^ 2) * (Real.pi / A) := by
    simp only [l]
    field_simp
    ring
  rw [hv] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hn (div_pos Real.pi_pos hp))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
