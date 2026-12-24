module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Interpolate
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! Comparisons of the largest values of two transfer kernels: a change of
variables, complex conjugation, a bounded change of the potential, a pointwise
bound by a positive kernel, and the mixed kernel of two feature maps. See
continuity/smooth-charge.md, lines 41–66. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {Y A : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [Fintype A] {μ : Measure Y} [IsFiniteMeasure μ]

/-- A kernel read in new variables. -/
def pull (e : Y ≃ₜ Y) (K : C(Y × Y, ℂ)) : C(Y × Y, ℂ) :=
  ⟨fun p => K (e p.1, e p.2), K.continuous.comp
    ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))⟩

theorem top_pull_le (e : Y ≃ₜ Y) (he : MeasurePreserving e μ μ) (K : C(Y × Y, ℂ)) :
    top μ (pull e K) ≤ top μ K := by
  refine top_le ⟨top_nonneg _, fun f => ?_⟩
  let g : C(Y, ℂ) := ⟨f ∘ e.symm, f.continuous.comp e.symm.continuous⟩
  have h1 : dot μ f (op μ (pull e K) f) = dot μ g (op μ K g) := by
    rw [dot_op, dot_op, ← he.integral_comp e.measurableEmbedding
      (fun x => ∫ y, conj (g x) * K (x, y) * g y ∂μ)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← he.integral_comp e.measurableEmbedding (fun y => conj (g (e x)) * K (e x, y) * g y)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change _ = conj (f (e.symm (e x))) * K (e x, e y) * f (e.symm (e y))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rfl
  have h0 : moment μ (op μ (pull e K)) f 0 = moment μ (op μ K) g 0 := by
    rw [moment_zero, moment_zero, ← he.integral_comp e.measurableEmbedding (fun y => ‖g y‖^2)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖f x‖^2 = ‖f (e.symm (e x))‖^2
    rw [e.symm_apply_apply]
  rw [moment_one, h1, h0, ← moment_one]
  exact (bounded_top K).2 g

theorem top_pull (e : Y ≃ₜ Y) (he : MeasurePreserving e μ μ) (K : C(Y × Y, ℂ)) :
    top μ (pull e K) = top μ K := by
  refine le_antisymm (top_pull_le e he K) ?_
  have hs : MeasurePreserving e.symm μ μ := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [← he.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp only [Homeomorph.symm_comp_self, Measure.map_id, he.map_eq]
  have h := top_pull_le e.symm hs (pull e K)
  have hk : pull e.symm (pull e K) = K := by
    ext p
    change K (e (e.symm p.1), e (e.symm p.2)) = K p
    rw [e.apply_symm_apply, e.apply_symm_apply]
  rwa [hk] at h

theorem top_conj_le (K : C(Y × Y, ℂ)) : top μ (star K) ≤ top μ K := by
  refine top_le ⟨top_nonneg _, fun f => ?_⟩
  have h1 : dot μ f (op μ (star K) f) = conj (dot μ (star f) (op μ K (star f))) := by
    rw [dot_op, dot_op, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change conj (f x) * conj (K (x, y)) * f y =
      conj (conj (conj (f x)) * K (x, y) * conj (f y))
    simp only [map_mul, Complex.conj_conj]
  have h0 : moment μ (op μ (star K)) f 0 = moment μ (op μ K) (star f) 0 := by
    rw [moment_zero, moment_zero]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖f x‖^2 = ‖conj (f x)‖^2
    rw [RCLike.norm_conj]
  rw [moment_one, h1, Complex.conj_re, h0, ← moment_one]
  exact (bounded_top K).2 _

theorem top_conj (K : C(Y × Y, ℂ)) : top μ (star K) = top μ K :=
  le_antisymm (top_conj_le K) (by simpa only [star_star] using top_conj_le (μ := μ) (star K))

/-- A bounded change of the potential changes the largest value by a factor. -/
theorem top_potential_le {V W : C(Y, ℝ)} {c : ℝ} (hc : ∀ y, V y ≤ W y + c) (K : C(Y × Y, ℂ)) :
    top μ (transfer V K) ≤ Real.exp c * top μ (transfer W K) := by
  refine top_le ⟨mul_nonneg (Real.exp_pos _).le (top_nonneg _), fun f => ?_⟩
  let g : C(Y, ℂ) := ⟨fun y => (Real.exp ((V y - W y) / 2) : ℂ) * f y,
    (Complex.continuous_ofReal.comp ((V.continuous.sub W.continuous).div_const 2).rexp).mul
      f.continuous⟩
  have hn (r : ℝ) (y : Y) : ‖(Real.exp r : ℂ)‖ = Real.exp r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb := weighted_form_le (μ := μ) W K (halfWeight V * f) g fun y => by
    change ‖(Real.exp (V y / 2) : ℂ) * f y‖ = Real.exp (W y / 2) *
      ‖(Real.exp ((V y - W y) / 2) : ℂ) * f y‖
    rw [norm_mul, norm_mul, hn _ y, hn _ y, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [moment_one, dot_transfer]
  refine hb.trans ?_
  rw [mul_comm (Real.exp c), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (top_nonneg _)
  rw [moment_zero, moment_zero, ← integral_const_mul]
  refine integral_mono (integrable_of_continuous μ (g.continuous.norm.pow 2))
    (integrable_of_continuous μ ((f.continuous.norm.pow 2).const_mul _)) fun y => ?_
  change ‖(Real.exp ((V y - W y) / 2) : ℂ) * f y‖^2 ≤ Real.exp c * ‖f y‖^2
  rw [norm_mul, hn _ y, mul_pow, ← Real.exp_natCast_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  push_cast
  linarith only [hc y]

/-- A pointwise bound by a kernel with nonnegative values. -/
theorem top_dominated {K L : C(Y × Y, ℂ)} {k : Y × Y → ℝ} (hL : ∀ p, L p = (k p : ℂ))
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ p, ‖K p‖ ≤ c * k p) : top μ K ≤ c * top μ L := by
  refine top_le ⟨mul_nonneg hc (top_nonneg _), fun f => ?_⟩
  let g : C(Y, ℂ) := ⟨fun y => (‖f y‖ : ℂ), Complex.continuous_ofReal.comp f.continuous.norm⟩
  have hk : Continuous k := by
    have : k = fun p => (L p).re := funext fun p => by rw [hL, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp L.continuous
  let G := fun x y => ‖f x‖ * (c * k (x, y)) * ‖f y‖
  have hG (x : Y) : Continuous (G x) :=
    (continuous_const.mul ((hk.comp (Continuous.prodMk_right x)).const_mul c)).mul f.continuous.norm
  have h1 : ‖dot μ f (op μ K f)‖ ≤ ∫ x, ∫ y, G x y ∂μ ∂μ := by
    rw [dot_op]
    have hi : Continuous fun x => ∫ y, G x y ∂μ := by
      have hu : Continuous (Function.uncurry G) :=
        ((f.continuous.norm.comp continuous_fst).mul (hk.const_mul c)).mul
          (f.continuous.norm.comp continuous_snd)
      simpa only [Measure.restrict_univ] using
        continuous_parametric_integral_of_continuous (μ := μ) (f := G) hu isCompact_univ
    refine norm_integral_le_of_norm_le (integrable_of_continuous μ hi)
      (Eventually.of_forall fun x => norm_integral_le_of_norm_le (integrable_of_continuous μ (hG x))
        (Eventually.of_forall fun y => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
      (norm_nonneg _)
  have h2 : ((∫ x, ∫ y, G x y ∂μ ∂μ : ℝ) : ℂ) = c * dot μ g (op μ L g) := by
    rw [dot_op, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change ((‖f x‖ * (c * k (x, y)) * ‖f y‖ : ℝ) : ℂ) =
      c * (conj (‖f x‖ : ℂ) * L (x, y) * (‖f y‖ : ℂ))
    rw [hL, Complex.conj_ofReal]
    push_cast
    ring
  have h3 := congrArg Complex.re h2
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h3
  have h0 : moment μ (op μ K) f 0 = moment μ (op μ L) g 0 := by
    rw [moment_zero, moment_zero]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖f x‖^2 = ‖(‖f x‖ : ℂ)‖^2
    rw [Complex.norm_real, norm_norm]
  rw [moment_one, h0, mul_assoc]
  refine (Complex.re_le_norm _).trans (h1.trans ?_)
  rw [h3, ← moment_one]
  exact mul_le_mul_of_nonneg_left ((bounded_top L).2 g) hc

/-- The mixed kernel lies below the geometric mean of the diagonal kernels. -/
theorem top_mixed_le (V : C(Y, ℝ)) (Φ Ψ : A → C(Y, ℂ)) {r : ℝ} (hr : 0 ≤ r)
    (h1 : top μ (transfer V (expKernel (gram Φ Φ))) ≤ r)
    (h2 : top μ (transfer V (expKernel (gram Ψ Ψ))) ≤ r) :
    top μ (transfer V (expKernel (gram Φ Ψ))) ≤ r := by
  refine top_le ⟨hr, fun f => ?_⟩
  let g := halfWeight V * f
  have hs := feature_schwarz (μ := μ) Φ Ψ g g
  have hm := moment_zero_nonneg (μ := μ) (op μ (transfer V (expKernel (gram Φ Ψ)))) f
  have hb (K : C(Y × Y, ℂ)) (hK : top μ (transfer V K) ≤ r) :
      (dot μ g (op μ K g)).re ≤ r * moment μ (op μ (transfer V (expKernel (gram Φ Ψ)))) f 0 := by
    have h := (bounded_top (μ := μ) (transfer V K)).2 f
    rw [moment_one, dot_transfer] at h
    refine h.trans ?_
    rw [moment_zero, ← moment_zero (μ := μ) (op μ (transfer V (expKernel (gram Φ Ψ))))]
    exact mul_le_mul_of_nonneg_right hK hm
  rw [moment_one, dot_transfer]
  refine (Complex.re_le_norm _).trans (le_of_sq_le_sq ?_ (mul_nonneg hr hm))
  exact hs.trans ((mul_le_mul (hb _ h1) (hb _ h2) ((positive_gram Ψ).nonneg _)
    (mul_nonneg hr hm)).trans_eq (sq _).symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
