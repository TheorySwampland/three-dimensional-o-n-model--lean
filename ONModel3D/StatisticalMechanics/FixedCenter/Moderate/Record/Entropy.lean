module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Chain

/-! One step of the chain rule with the chi-square bound, the resulting bound of the relative
entropy, and its variational lower bound. See research/critical-state/work/moderate.md,
section 三, items 3 and 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω A κ : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ]

variable {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : κ → A → Ω → ℝ} {J J₀ S : Finset κ} {i : κ} {c : ℝ}

theorem chi_le {c b p : ℝ} (hc : 0 < c) (hb : c ≤ b) :
    p * (p / b - 1) ≤ c⁻¹ * (p - b) ^ 2 + (p - b) := by
  have h0 : 0 < b := hc.trans_le hb
  have h1 : p * (p / b - 1) = b⁻¹ * (p - b) ^ 2 + (p - b) := by
    field_simp
    ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_right (inv_anti₀ hc hb) (sq_nonneg (p - b))
  linarith

theorem log_ratio_le {e s p b : ℝ} (he : 0 < e) (hs : 0 < s) (hp : 0 < p) (hb : 0 < b) :
    e * p * Real.log (e * p / (s * b)) ≤
      Real.log (e / s) * (e * p) + e * (p * (p / b - 1)) := by
  have h1 : Real.log (e * p / (s * b)) = Real.log (e / s) + Real.log (p / b) := by
    rw [← Real.log_mul (div_pos he hs).ne' (div_pos hp hb).ne', mul_div_mul_comm]
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hb))
    (mul_pos he hp).le
  rw [h1]
  linarith

theorem gibbs_le {t q y : ℝ} (ht : 0 < t) (hq : 0 < q) :
    t * y ≤ t * Real.log (t / q) + (-1) * t + 1 * (q * Real.exp y) := by
  have h1 := Real.add_one_le_exp (y - Real.log (t / q))
  rw [Real.exp_sub, Real.exp_log (div_pos ht hq)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht.le
  have h3 : t * (Real.exp y / (t / q)) = q * Real.exp y := by
    field_simp
  rw [h3] at h2
  linarith

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
theorem local_ratio : Local (J₀ ∪ S) fun x =>
    Real.log (evidence μ f (J₀ ∪ S) x / split μ f J₀ S x) := fun x y h => by
  have h1 : evidence μ f (J₀ ∪ S) x = evidence μ f (J₀ ∪ S) y := local_moment x y h
  have h2 : evidence μ f J₀ x = evidence μ f J₀ y :=
    local_moment x y fun i hi => h i (Finset.mem_union_left _ hi)
  have h3 : ∏ i ∈ S, single μ f i (x i) = ∏ i ∈ S, single μ f i (y i) :=
    Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_union_right _ hi)]
  simp only [split, h1, h2, h3]

variable (hf : Kernel ρ f)
include hf

omit [SecondCountableTopology Ω] [BorelSpace A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.ratio_continuous : Continuous fun x =>
    Real.log (evidence μ f J x / split μ f J₀ S x) :=
  (hf.evidence_continuous.div hf.split_continuous fun x => (hf.split_pos x).ne').log
    fun x => (div_pos (hf.evidence_pos x) (hf.split_pos x)).ne'

/-- The mean chi-square distance of one new reading. -/
theorem Kernel.integral_chi_le (hc : 0 < c) (hm : ∀ i a ω, c ≤ f i a ω) (hi : i ∉ J) :
    ∫ x, evidence μ f J x * (post μ f J (f i (x i)) x *
        (post μ f J (f i (x i)) x / single μ f i (x i) - 1)) ∂(Measure.pi fun _ => ρ) ≤
      c⁻¹ * ∫ a, gap μ ρ f J (f i a) (single μ f i a) ∂ρ := by
  have hP := hf.predict_continuous (μ := μ) J i
  have hb := hf.single_continuous (μ := μ) i
  have he := hf.evidence_continuous (μ := μ) (J := J)
  have hb' : Continuous fun p : (κ → A) × A => single μ f i p.2 := hb.comp continuous_snd
  have hs : Continuous fun p : (κ → A) × A =>
      evidence μ f J p.1 * (post μ f J (f i p.2) p.1 - single μ f i p.2) ^ 2 :=
    (he.comp continuous_fst).mul ((hP.sub hb').pow 2)
  have hΘ : Continuous (Function.uncurry fun (x : κ → A) (a : A) => evidence μ f J x *
      (post μ f J (f i a) x * (post μ f J (f i a) x / single μ f i a - 1))) :=
    (he.comp continuous_fst).mul (hP.mul ((hP.div hb' fun p => (hf.single_pos i p.2).ne').sub
      continuous_const))
  have h1 := integral_fresh (ρ := ρ) hi hΘ fun a x y h => by
    have h2 : evidence μ f J x = evidence μ f J y := local_moment x y h
    simp only [h2, local_post (μ := μ) (f := f) (G := f i a) x y h]
  have h3 := integral_integral_swap (μ := Measure.pi fun _ : κ => ρ) (ν := ρ)
    (f := fun x a => evidence μ f J x * (post μ f J (f i a) x - single μ f i a) ^ 2)
      (integrable_continuous hs)
  refine h1.trans_le ?_
  change _ = ∫ a, gap μ ρ f J (f i a) (single μ f i a) ∂ρ at h3
  rw [← h3, ← integral_const_mul]
  refine integral_mono (integrable_continuous (by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := ρ) hΘ isCompact_univ)) ((integrable_continuous (by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := ρ) (f := fun x a => evidence μ f J x * (post μ f J (f i a) x - single μ f i a) ^ 2)
        hs isCompact_univ)).const_mul _) fun x => ?_
  have hx : Continuous fun a : A => (x, a) := continuous_const.prodMk continuous_id
  have h5 := integral_combine (ν := ρ) (hs.comp hx) (hP.comp hx) hb
    (continuous_const (y := (0 : ℝ))) (c * evidence μ f J x) (-(c * evidence μ f J x)) 0
  have h6 : ∫ a, evidence μ f J x * (post μ f J (f i a) x *
      (post μ f J (f i a) x / single μ f i a - 1)) ∂ρ ≤
        ∫ a, c⁻¹ * (evidence μ f J x * (post μ f J (f i a) x - single μ f i a) ^ 2 +
          c * evidence μ f J x * post μ f J (f i a) x +
            (-(c * evidence μ f J x)) * single μ f i a + 0 * 0) ∂ρ := by
    refine integral_mono (integrable_continuous (hΘ.comp hx)) (integrable_continuous
      (continuous_const.mul ((((hs.comp hx).add (continuous_const.mul (hP.comp hx))).add
        (continuous_const.mul hb)).add continuous_const))) fun a => ?_
    refine (mul_le_mul_of_nonneg_left (chi_le hc (hf.le_single hm i a))
      (hf.evidence_pos x).le).trans_eq ?_
    field_simp
    ring
  refine h6.trans_eq ?_
  rw [integral_const_mul]
  refine congrArg (c⁻¹ * ·) (h5.trans ?_)
  change _ + _ * ∫ a, post μ f J (f i a) x ∂ρ + _ * ∫ a, single μ f i a ∂ρ + _ = _
  rw [hf.integral_predict, hf.integral_single]
  simp

/-- One step of the chain rule. -/
theorem Kernel.entropy_step (hc : 0 < c) (hm : ∀ i a ω, c ≤ f i a ω) (hi : i ∉ J₀ ∪ S) :
    excessEntropy μ ρ f J₀ (insert i S) ≤ excessEntropy μ ρ f J₀ S +
      c⁻¹ * ∫ a, gap μ ρ f (J₀ ∪ S) (f i a) (single μ f i a) ∂ρ := by
  have hiS : i ∉ S := fun h => hi (Finset.mem_union_right _ h)
  have h1 := hf.integral_marginal (μ := μ) (Finset.subset_insert i (J₀ ∪ S))
    (hf.ratio_continuous (μ := μ) (J := J₀ ∪ S) (J₀ := J₀) (S := S))
      (local_ratio (J₀ := J₀) (S := S)) (continuous_const (y := (1 : ℝ)))
  have hP : Continuous fun x : κ → A => post μ f (J₀ ∪ S) (f i (x i)) x :=
    (hf.predict_continuous (J₀ ∪ S) i).comp (continuous_id.prodMk (continuous_apply i))
  have hb : Continuous fun x : κ → A => single μ f i (x i) :=
    (hf.single_continuous i).comp (continuous_apply i)
  have hr := hf.ratio_continuous (μ := μ) (J := J₀ ∪ S) (J₀ := J₀) (S := S)
  have he := hf.evidence_continuous (μ := μ) (J := J₀ ∪ S)
  have he' := hf.evidence_continuous (μ := μ) (J := insert i (J₀ ∪ S))
  have hu : Continuous fun x => evidence μ f (J₀ ∪ S) x * (post μ f (J₀ ∪ S) (f i (x i)) x *
      (post μ f (J₀ ∪ S) (f i (x i)) x / single μ f i (x i) - 1)) :=
    he.mul (hP.mul ((hP.div hb fun x => (hf.single_pos i _).ne').sub continuous_const))
  have h2 : excessEntropy μ ρ f J₀ S = ∫ x, Real.log (evidence μ f (J₀ ∪ S) x /
      split μ f J₀ S x) * evidence μ f (J₀ ∪ S) x ∂(Measure.pi fun _ => ρ) :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have h3 := integral_add (μ := Measure.pi fun _ : κ => ρ)
    (integrable_continuous (hr.mul he')) (integrable_continuous hu)
  refine le_trans ?_ (add_le_add (h1.trans h2.symm).le (hf.integral_chi_le hc hm hi))
  refine le_trans ?_ h3.le
  rw [excessEntropy, Finset.union_insert]
  refine integral_mono (integrable_continuous (he'.mul hf.ratio_continuous))
    (integrable_continuous ((hr.mul he').add hu)) fun x => ?_
  have hp : 0 < post μ f (J₀ ∪ S) (f i (x i)) x := by
    have h := hf.evidence_pos (μ := μ) (J := insert i (J₀ ∪ S)) x
    rw [hf.evidence_insert hi] at h
    exact pos_of_mul_pos_right h (hf.evidence_pos x).le
  have h4 : split μ f J₀ (insert i S) x = split μ f J₀ S x * single μ f i (x i) := by
    rw [split, Finset.prod_insert hiS, split]
    ring
  change evidence μ f (insert i (J₀ ∪ S)) x * _ ≤
    Real.log _ * evidence μ f (insert i (J₀ ∪ S)) x + _
  rw [hf.evidence_insert hi, h4]
  exact log_ratio_le (hf.evidence_pos x) (hf.split_pos x) hp (hf.single_pos i _)

/-- The entropy is bounded by the sum of the mean square distances for all readings. -/
theorem Kernel.entropy_le (hc : 0 < c) (hm : ∀ i a ω, c ≤ f i a ω) (h : Disjoint J₀ S) :
    excessEntropy μ ρ f J₀ S ≤
      c⁻¹ * ∑ i ∈ S, ∫ a, gap μ ρ f Finset.univ (f i a) (single μ f i a) ∂ρ := by
  induction S using Finset.induction_on with
  | empty =>
    simp [excessEntropy, split, (hf.evidence_pos _).ne']
  | insert i S hi ih =>
    rw [Finset.disjoint_insert_right] at h
    have h1 := hf.entropy_step (μ := μ) hc hm (Finset.notMem_union.mpr ⟨h.1, hi⟩)
    have h2 := integral_mono (μ := ρ) (integrable_continuous (hf.gap_continuous (μ := μ) (J₀ ∪ S) i))
      (integrable_continuous (hf.gap_continuous (μ := μ) Finset.univ i)) fun a =>
        hf.gap_mono (Finset.subset_univ (J₀ ∪ S)) (hf.section_continuous i a) (single μ f i a)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hc).le
    rw [Finset.sum_insert hi, mul_add]
    linarith [ih h.2]

/-- The entropy variational bound. -/
theorem Kernel.variation_le {ψ : (κ → A) → ℝ} (hψ : Continuous ψ)
    (h : ∫ x, split μ f J₀ S x * Real.exp (ψ x) ∂(Measure.pi fun _ => ρ) ≤ 1) :
    ∫ x, evidence μ f (J₀ ∪ S) x * ψ x ∂(Measure.pi fun _ => ρ) ≤ excessEntropy μ ρ f J₀ S := by
  have he := hf.evidence_continuous (μ := μ) (J := J₀ ∪ S)
  have hr := he.mul (hf.ratio_continuous (μ := μ) (J := J₀ ∪ S) (J₀ := J₀) (S := S))
  have hq := (hf.split_continuous (μ := μ) (J₀ := J₀) (S := S)).mul hψ.rexp
  have h1 := integral_combine (ν := Measure.pi fun _ : κ => ρ) hr he hq
    (continuous_const (y := (0 : ℝ))) (-1) 1 0
  have h2 := hf.integral_moment_one (μ := μ) (J := J₀ ∪ S) (continuous_const (y := (1 : ℝ)))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
  have h3 : ∫ x, evidence μ f (J₀ ∪ S) x ∂(Measure.pi fun _ => ρ) = 1 := h2
  have h4 := integral_mono (μ := Measure.pi fun _ : κ => ρ) (integrable_continuous (he.mul hψ))
    (integrable_continuous (((hr.add (he.const_mul (-1))).add (hq.const_mul 1)).add
      ((continuous_const (y := (0 : ℝ))).const_mul 0))) fun x =>
        (gibbs_le (y := ψ x) (hf.evidence_pos x)
          (hf.split_pos (μ := μ) (J₀ := J₀) (S := S) x)).trans_eq (by simp)
  refine h4.trans (h1.le.trans ?_)
  rw [h3]
  change excessEntropy μ ρ f J₀ S + _ + 1 * (∫ x, split μ f J₀ S x * Real.exp (ψ x)
    ∂(Measure.pi fun _ => ρ)) + _ ≤ _
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
