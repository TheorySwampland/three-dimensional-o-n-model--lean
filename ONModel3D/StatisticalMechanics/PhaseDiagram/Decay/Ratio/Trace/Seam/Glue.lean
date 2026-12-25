module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-! The one-sided integrals of a seam are square integrable over the records and
their products integrate to the pairing of the two sides, plateau/seamfield.md (1).
The factors of a record are dominated by an exponential of the Gaussian variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory ProbabilityTheory
open StatisticalMechanics.LeeYang (prior)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate InnerProductSpace NNReal

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {b : I → ℝ≥0} {ρ : Site → I}

instance : SFinite (prior I N) :=
  haveI : SigmaFinite (prior I N) := inferInstance
  instSFiniteOfSigmaFinite

/-- The envelope of the factors of a record. -/
def envelope (b : I → ℝ≥0) (ξ : I × Fin N → ℝ) : ℝ := ∏ p, Real.exp (√(b p.1) * |ξ p|)

theorem envelope_pos (b : I → ℝ≥0) (ξ : I × Fin N → ℝ) : 0 < envelope b ξ :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem continuous_envelope (b : I → ℝ≥0) : Continuous (envelope (N := N) b) :=
  continuous_finsetProd _ fun p _ => (continuous_const.mul (continuous_apply p).abs).rexp

theorem integrable_abs_exp (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem integrable_envelope_sq (b : I → ℝ≥0) :
    Integrable (fun q : Record I N => envelope b q.1 ^ 2) (law N b) := by
  have he (ξ : I × Fin N → ℝ) : envelope b ξ ^ 2 = ∏ p, Real.exp (2 * √(b p.1) * |ξ p|) := by
    rw [envelope, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ => by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  have h : Integrable (fun ξ : I × Fin N → ℝ => envelope b ξ ^ 2)
      (Measure.pi fun _ => gaussianReal 0 1) := by
    simp only [he]
    exact Integrable.fintype_prod fun p => integrable_abs_exp _
  exact h.comp_fst _

theorem norm_factor_le (hij : i ≠ j) (b : I → ℝ≥0) (q : Record I N) (σ : I → Spin N) :
    ‖factor i j b q σ‖ ≤ envelope b q.1 := by
  have h1 : ‖∏ p, tone i j σ p ^ q.2 p‖ ≤ 1 := by
    rw [norm_prod]
    refine (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, 
        (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)⟩)
      ⟨zero_le_one, le_rfl⟩ fun p _ => ⟨norm_nonneg _, ?_⟩).2
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    unfold tone
    split_ifs
    · rw [RCLike.norm_conj]
      exact Growth.norm_coord_le hij _
    · exact Growth.norm_coord_le hij _
  have h2 : tail i j (fun x => b x) q.1 σ ≤ ∑ p : I × Fin N, √(b p.1) * |q.1 p| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun l _ => ?_
    have hs : |(σ x).val l| ≤ 1 := (PiLp.norm_apply_le (σ x).val l).trans_eq
      (mem_sphere_zero_iff_norm.mp (σ x).property)
    have hp : 0 ≤ penalty i j (fun x => (b x : ℝ)) x l * (σ x).val l ^ 2 := by
      refine mul_nonneg ?_ (sq_nonneg _)
      unfold penalty
      split_ifs
      exacts [by positivity, le_rfl]
    have hf : field i j (fun x => (b x : ℝ)) q.1 x l * (σ x).val l ≤ √(b x) * |q.1 (x, l)| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) hs).trans ?_
      unfold field
      split_ifs
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      · rw [abs_zero]
        positivity
    linarith only [hp, hf]
  rw [factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, envelope,
    ← Real.exp_sum]
  exact (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le zero_le_one).trans_eq
    (one_mul _)

/-- The weighted observable of one side. -/
def weighted (i j : Fin N) (u v : E → I) (J : E → ℝ) (ρ : Site → I) (W : Word)
    (σ : I → Spin N) : ℂ := observe i j (σ ∘ ρ) W * (Real.exp (exchange u v J σ) : ℂ)

omit [Fintype I] in
theorem continuous_weighted (i j : Fin N) (u v : E → I) (J : E → ℝ) (ρ : Site → I) (W : Word) :
    Continuous (weighted i j u v J ρ W) := (continuous_side i j ρ W).mul
  (Complex.continuous_ofReal.comp (continuous_exchange (u := u) (v := v) (J := J) N).rexp)

omit [Fintype I] in
theorem exists_weighted (i j : Fin N) (u v : E → I) (J : E → ℝ) (ρ : Site → I) (W : Word) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ, ‖weighted i j u v J ρ W σ‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_weighted i j u v J ρ W).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun σ => (hC σ (Set.mem_univ σ)).trans (le_max_left _ _)⟩

theorem half_eq (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I) (W : Word)
    (q : Record I N) : half i j u v J b ρ W q =
      ∫ σ, weighted i j u v J ρ W σ * factor i j b q σ ∂prior I N := by
  rw [half]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [weighted]
  ring

theorem continuous_pair (i j : Fin N) (b : I → ℝ≥0) :
    Continuous fun p : Record I N × (I → Spin N) => factor i j b p.1 p.2 := by
  have hp : Continuous fun p : ℕ × ℂ => p.2 ^ p.1 :=
    continuous_prod_of_discrete_left.mpr fun n => continuous_pow n
  refine (continuous_finsetProd _ fun s _ => ?_).mul (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp ?_))
  · have hs : Continuous fun t : Record I N × (I → Spin N) =>
        ((t.1.2 s, tone i j t.2 s) : ℕ × ℂ) :=
      ((continuous_apply s).comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_tone i j s).comp continuous_snd)
    exact hp.comp hs
  · refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun l _ => ?_
    have hs := (continuous_site (N := N) l x).comp
      (continuous_snd (X := Record I N) (Y := I → Spin N))
    refine Continuous.sub (Continuous.mul ?_ hs) (continuous_const.mul (hs.pow 2))
    unfold field
    split_ifs
    · exact continuous_const.mul ((continuous_apply (x, l)).comp
        (continuous_fst.comp continuous_fst))
    · exact continuous_const

theorem measurable_half (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (W : Word) : Measurable (half i j u v J b ρ W) := by
  have hc : Continuous (Function.uncurry fun (q : Record I N) (σ : I → Spin N) =>
      weighted i j u v J ρ W σ * factor i j b q σ) :=
    ((continuous_weighted i j u v J ρ W).comp continuous_snd).mul (continuous_pair i j b)
  have h := continuous_parametric_integral_of_continuous (μ := prior I N) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  rw [funext (half_eq i j u v J b ρ W)]
  exact h.measurable

theorem norm_half_le (hij : i ≠ j) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (W : Word) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Record I N, ‖half i j u v J b ρ W q‖ ≤
      C * envelope b q.1 := by
  obtain ⟨C, hC, hb⟩ := exists_weighted i j u v J ρ W
  refine ⟨C, hC, fun q => ?_⟩
  rw [half_eq]
  refine (norm_integral_le_of_norm_le_const (C := C * envelope b q.1) (.of_forall fun σ => ?_)).trans_eq
    (by simp)
  rw [norm_mul]
  exact mul_le_mul (hb σ) (norm_factor_le hij b q σ) (norm_nonneg _) hC

/-- The one-sided integrals are square integrable over the records. -/
theorem memLp_half (hij : i ≠ j) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (W : Word) : MemLp (half (N := N) i j u v J b ρ W) 2 (law N b) := by
  obtain ⟨C, hC, hb⟩ := norm_half_le hij u v J b ρ W
  have hg : MemLp (fun q : Record I N => envelope b q.1) 2 (law N b) :=
    (memLp_two_iff_integrable_sq
      ((continuous_envelope b).comp continuous_fst).aestronglyMeasurable).mpr
      (integrable_envelope_sq b)
  refine hg.of_le_mul (c := C) (measurable_half i j u v J b ρ W).aestronglyMeasurable
    (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (envelope_pos b q.1).le]
  exact hb q

/-- The product of two one-sided integrals over the records, seamfield.md (1). -/
theorem integral_half (hij : i ≠ j) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (F G : Word) :
    ∫ q, half i j u v J b ρ F q * conj (half i j u v J b ρ G q) ∂law N b =
      ∫ p, weighted i j u v J ρ F p.1 * conj (weighted i j u v J ρ G p.2) *
        (Real.exp (∑ x, b x * (⟪(p.1 x).val, (p.2 x).val⟫_ℝ - 1)) : ℂ)
          ∂(prior I N).prod (prior I N) := by
  let f := weighted i j u v J ρ F
  let g := weighted i j u v J ρ G
  let Φ (q : Record I N) (p : (I → Spin N) × (I → Spin N)) : ℂ :=
    (f p.1 * factor i j b q p.1) * conj (g p.2 * factor i j b q p.2)
  have h1 (q : Record I N) : half i j u v J b ρ F q * conj (half i j u v J b ρ G q) =
      ∫ p, Φ q p ∂(prior I N).prod (prior I N) := by
    rw [half_eq, half_eq, ← integral_conj]
    exact (integral_prod_mul (μ := prior I N) (ν := prior I N)
      (fun σ => f σ * factor i j b q σ) fun τ => conj (g τ * factor i j b q τ)).symm
  have hc : Continuous (Function.uncurry Φ) := by
    have hf := continuous_weighted i j u v J ρ F
    have hg := continuous_weighted i j u v J ρ G
    have h2 (s : (I → Spin N) × (I → Spin N) → (I → Spin N)) (hs : Continuous s) :
        Continuous fun t : Record I N × ((I → Spin N) × (I → Spin N)) =>
          factor i j b t.1 (s t.2) :=
      (continuous_pair i j b).comp (continuous_fst.prodMk (hs.comp continuous_snd))
    exact ((hf.comp (continuous_fst.comp continuous_snd)).mul (h2 _ continuous_fst)).mul
      (Complex.continuous_conj.comp ((hg.comp (continuous_snd.comp continuous_snd)).mul
        (h2 _ continuous_snd)))
  obtain ⟨A, hA, hfA⟩ := exists_weighted i j u v J ρ F
  obtain ⟨B, hB, hgB⟩ := exists_weighted i j u v J ρ G
  have hi : Integrable (Function.uncurry Φ) ((law N b).prod ((prior I N).prod (prior I N))) := by
    refine (((integrable_envelope_sq b).comp_fst _).const_mul (A * B)).mono'
      hc.aestronglyMeasurable (.of_forall fun t => ?_)
    change ‖(f t.2.1 * factor i j b t.1 t.2.1) * conj (g t.2.2 * factor i j b t.1 t.2.2)‖ ≤ _
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_mul]
    have he := envelope_pos b t.1.1
    calc _ ≤ (A * envelope b t.1.1) * (B * envelope b t.1.1) := by
          gcongr
          exacts [hfA _, norm_factor_le hij b _ _, hgB _, norm_factor_le hij b _ _]
      _ = _ := by ring
  simp only [h1]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have h3 (q : Record I N) : Φ q p = f p.1 * conj (g p.2) *
      (factor i j b q p.1 * conj (factor i j b q p.2)) := by
    simp only [Φ, map_mul]
    ring
  simp only [h3]
  rw [integral_const_mul, integral_factor hij]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
