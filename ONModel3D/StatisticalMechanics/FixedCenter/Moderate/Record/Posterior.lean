module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Experiment

/-! Posterior means for conditionally independent readings, their mean square distance to the
prior mean, its growth with the number of readings, and the variance bound. See
research/critical-state/work/moderate.md, section 三, items 1 and 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω A κ : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ]

/-- The unnormalized posterior mean. -/
def moment (μ : Measure Ω) (f : κ → A → Ω → ℝ) (J : Finset κ) (G : Ω → ℝ) (x : κ → A) : ℝ :=
  ∫ ω, G ω * joint f J x ω ∂μ

/-- The density of the outcomes of the readings in `J`. -/
def evidence (μ : Measure Ω) (f : κ → A → Ω → ℝ) (J : Finset κ) (x : κ → A) : ℝ :=
  moment μ f J (fun _ => 1) x

/-- The posterior mean, given the outcomes of the readings in `J`. -/
def post (μ : Measure Ω) (f : κ → A → Ω → ℝ) (J : Finset κ) (G : Ω → ℝ) (x : κ → A) : ℝ :=
  moment μ f J G x / evidence μ f J x

/-- The mean square distance of the posterior mean to a constant. -/
def gap (μ : Measure Ω) (ρ : Measure A) (f : κ → A → Ω → ℝ) (J : Finset κ) (G : Ω → ℝ)
    (c : ℝ) : ℝ :=
  ∫ x, evidence μ f J x * (post μ f J G x - c) ^ 2 ∂Measure.pi fun _ => ρ

variable {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : κ → A → Ω → ℝ} {J J' : Finset κ} {Φ Ψ : (κ → A) → ℝ} {G : Ω → ℝ}

theorem integral_combine {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {u v w z : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) (hz : Continuous z) (r s t : ℝ) :
    ∫ x, (u x + r * v x + s * w x + t * z x) ∂ν =
      ∫ x, u x ∂ν + r * ∫ x, v x ∂ν + s * ∫ x, w x ∂ν + t * ∫ x, z x ∂ν := by
  have hi {g : X → ℝ} (hg : Continuous g) : Integrable g ν := integrable_continuous hg
  have h1 : Integrable (fun x => u x + r * v x) ν := (hi hu).add ((hi hv).const_mul r)
  have h2 : Integrable (fun x => u x + r * v x + s * w x) ν := h1.add ((hi hw).const_mul s)
  rw [integral_add h2 ((hi hz).const_mul t), integral_add h1 ((hi hw).const_mul s),
    integral_add (hi hu) ((hi hv).const_mul r)]
  simp only [integral_const_mul]

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure μ] in
theorem local_moment : Local J (moment μ f J G) := fun x y h => by
  simp only [moment, local_joint (f := f) _ x y h]

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure μ] in
theorem local_post : Local J (post μ f J G) := fun x y h => by
  rw [post, evidence, local_moment x y h, local_moment x y h, post, evidence]

variable (hf : Kernel ρ f)
include hf

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.integrable_section (hG : Continuous G) (x : κ → A) :
    Integrable (fun ω => G ω * joint f J x ω) μ :=
  integrable_continuous (hG.mul ((hf.joint_continuous J).comp
    (continuous_const.prodMk continuous_id)))

omit [SecondCountableTopology Ω] [BorelSpace A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.moment_continuous (hG : Continuous G) : Continuous (moment μ f J G) := by
  change Continuous fun x => ∫ ω, G ω * joint f J x ω ∂μ
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x ω => G ω * joint f J x ω)
        ((hG.comp continuous_snd).mul (hf.joint_continuous J)) isCompact_univ

omit [SecondCountableTopology Ω] [BorelSpace A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.evidence_continuous : Continuous (evidence μ f J) :=
  hf.moment_continuous continuous_const

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.evidence_pos (x : κ → A) : 0 < evidence μ f J x := by
  have hi := hf.integrable_section (μ := μ) (J := J) (G := fun _ => 1) continuous_const x
  refine (integral_pos_iff_support_of_nonneg
    (fun ω => mul_nonneg zero_le_one (hf.joint_pos J x ω).le) hi).mpr ?_
  have h : (Function.support fun ω => 1 * joint f J x ω) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (mul_pos one_pos (hf.joint_pos J x ω)).ne'
  rw [h, measure_univ]
  exact one_pos

omit [SecondCountableTopology Ω] [BorelSpace A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.post_continuous (hG : Continuous G) : Continuous (post μ f J G) :=
  (hf.moment_continuous hG).div hf.evidence_continuous fun x => (hf.evidence_pos x).ne'

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.evidence_mul_post (x : κ → A) :
    evidence μ f J x * post μ f J G x = moment μ f J G x :=
  mul_div_cancel₀ _ (hf.evidence_pos x).ne'

omit [T2Space A] [DecidableEq κ] in
theorem Kernel.integral_moment (hΦ : Continuous Φ) (hG : Continuous G) :
    ∫ x, Φ x * moment μ f J G x ∂(Measure.pi fun _ => ρ) =
      ∫ ω, G ω * ∫ x, Φ x * joint f J x ω ∂(Measure.pi fun _ => ρ) ∂μ := by
  have hc : Continuous fun p : (κ → A) × Ω => Φ p.1 * (G p.2 * joint f J p.1 p.2) :=
    (hΦ.comp continuous_fst).mul ((hG.comp continuous_snd).mul (hf.joint_continuous J))
  have h := integral_integral_swap (μ := Measure.pi fun _ : κ => ρ) (ν := μ)
    (f := fun x ω => Φ x * (G ω * joint f J x ω)) (integrable_continuous hc)
  simp only [moment, ← integral_const_mul]
  refine h.trans (integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae
    (ae_of_all _ fun x => ?_)))
  ring

/-- Readings outside the support of `Φ` do not change the moment. -/
theorem Kernel.integral_marginal (hJ : J ⊆ J') (hΦ : Continuous Φ) (hl : Local J Φ)
    (hG : Continuous G) : ∫ x, Φ x * moment μ f J' G x ∂(Measure.pi fun _ => ρ) =
      ∫ x, Φ x * moment μ f J G x ∂(Measure.pi fun _ => ρ) := by
  rw [hf.integral_moment hΦ hG, hf.integral_moment hΦ hG]
  simp only [hf.integral_joint hJ hΦ hl]

theorem Kernel.integral_moment_one (hG : Continuous G) :
    ∫ x, moment μ f J G x ∂(Measure.pi fun _ => ρ) = ∫ ω, G ω ∂μ := by
  have h := hf.integral_marginal (μ := μ) (Φ := fun _ => 1) (Finset.empty_subset J)
    continuous_const (fun _ _ _ => rfl) hG
  simpa only [one_mul, moment, joint, Finset.prod_empty, mul_one, integral_const, probReal_univ,
    smul_eq_mul] using h

/-- More readings increase the mean square distance. -/
theorem Kernel.gap_mono (hJ : J ⊆ J') (hG : Continuous G) (c : ℝ) :
    gap μ ρ f J G c ≤ gap μ ρ f J' G c := by
  let p : (κ → A) → ℝ := fun x => post μ f J G x - c
  let p' : (κ → A) → ℝ := fun x => post μ f J' G x - c
  have hp : Continuous p := (hf.post_continuous hG).sub continuous_const
  have hp' : Continuous p' := (hf.post_continuous hG).sub continuous_const
  have he := hf.evidence_continuous (μ := μ) (J := J)
  have he' := hf.evidence_continuous (μ := μ) (J := J')
  have hl : Local J p := fun x y h => congrArg (· - c) (local_post x y h)
  have h1 := hf.integral_marginal (μ := μ) hJ hp hl hG
  have h2 := hf.integral_marginal (μ := μ) hJ hp hl (continuous_const (y := (1 : ℝ)))
  have h3 := hf.integral_marginal (μ := μ) (Φ := fun x => p x ^ 2) hJ (hp.pow 2)
    (fun x y h => congrArg (· ^ 2) (hl x y h)) (continuous_const (y := (1 : ℝ)))
  have h0 : 0 ≤ ∫ x, evidence μ f J' x * (p' x - p x) ^ 2 ∂(Measure.pi fun _ => ρ) :=
    integral_nonneg fun x => mul_nonneg (hf.evidence_pos x).le (sq_nonneg _)
  have ha (x : κ → A) : evidence μ f J' x * (p' x - p x) ^ 2 =
      evidence μ f J' x * p' x ^ 2 + (-2) * (p x * moment μ f J' G x) +
        2 * c * (p x * moment μ f J' (fun _ => 1) x) +
          1 * (p x ^ 2 * moment μ f J' (fun _ => 1) x) := by
    rw [← hf.evidence_mul_post (G := G), ← evidence]
    ring
  have hb (x : κ → A) : evidence μ f J x * p x ^ 2 =
      0 + 1 * (p x * moment μ f J G x) + (-c) * (p x * moment μ f J (fun _ => 1) x) + 0 * 0 := by
    rw [← hf.evidence_mul_post (G := G), ← evidence]
    ring
  have ht {K : Finset κ} {g : Ω → ℝ} (hg : Continuous g) := hf.moment_continuous (μ := μ) (J := K) hg
  have h4 := integral_combine (ν := Measure.pi fun _ : κ => ρ) (he'.mul (hp'.pow 2))
    (hp.mul (ht (K := J') hG)) (hp.mul (ht (K := J') (continuous_const (y := (1 : ℝ)))))
      ((hp.pow 2).mul (ht (K := J') (continuous_const (y := (1 : ℝ))))) (-2) (2 * c) 1
  have h5 := integral_combine (ν := Measure.pi fun _ : κ => ρ) (continuous_const (y := (0 : ℝ)))
    (hp.mul (ht (K := J) hG)) (hp.mul (ht (K := J) (continuous_const (y := (1 : ℝ)))))
      (continuous_const (y := (0 : ℝ))) 1 (-c) 0
  have h6 : gap μ ρ f J G c = ∫ x, evidence μ f J x * p x ^ 2 ∂(Measure.pi fun _ => ρ) := rfl
  have h7 : gap μ ρ f J' G c = ∫ x, evidence μ f J' x * p' x ^ 2 ∂(Measure.pi fun _ => ρ) := rfl
  have h8 : ∫ x, p x ^ 2 * moment μ f J (fun _ => 1) x ∂(Measure.pi fun _ => ρ) =
      gap μ ρ f J G c := integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  simp only [Pi.mul_apply, Pi.pow_apply, ← ha, ← hb, integral_zero] at h4 h5
  rw [← h6] at h5
  rw [h4, ← h7, h1, h2, h3, h8] at h0
  linarith

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.gap_nonneg (c : ℝ) : 0 ≤ gap μ ρ f J G c :=
  integral_nonneg fun x => mul_nonneg (hf.evidence_pos x).le (sq_nonneg _)

/-- The mean square distance is at most the prior one. -/
theorem Kernel.gap_le (hG : Continuous G) (c : ℝ) :
    gap μ ρ f J G c ≤ ∫ ω, (G ω - c) ^ 2 ∂μ := by
  have hs : Continuous fun ω => (G ω - c) ^ 2 := (hG.sub continuous_const).pow 2
  have hp : Continuous fun x => (post μ f J G x - c) ^ 2 :=
    ((hf.post_continuous hG).sub continuous_const).pow 2
  rw [← hf.integral_moment_one (J := J) hs, gap]
  refine integral_mono (integrable_continuous (hf.evidence_continuous.mul hp))
    (integrable_continuous (hf.moment_continuous hs)) fun x => ?_
  set p := post μ f J G x with hpd
  have h1 : 0 ≤ ∫ ω, (G ω - p) ^ 2 * joint f J x ω ∂μ :=
    integral_nonneg fun ω => mul_nonneg (sq_nonneg _) (hf.joint_pos J x ω).le
  have h2 (ω : Ω) : (G ω - p) ^ 2 * joint f J x ω = (G ω - c) ^ 2 * joint f J x ω +
      (-(2 * (p - c))) * (G ω * joint f J x ω) + (p ^ 2 - c ^ 2) * (1 * joint f J x ω) +
        0 * 0 := by ring
  have hj : Continuous fun ω => joint f J x ω :=
    (hf.joint_continuous J).comp (continuous_const.prodMk continuous_id)
  have h3 := integral_combine (ν := μ) (hs.mul hj) (hG.mul hj)
    ((continuous_const (y := (1 : ℝ))).mul hj) (continuous_const (y := (0 : ℝ)))
      (-(2 * (p - c))) (p ^ 2 - c ^ 2) 0
  replace h1 := h1.trans_eq ((integral_congr_ae (ae_of_all _ h2)).trans h3)
  change 0 ≤ moment μ f J (fun ω => (G ω - c) ^ 2) x + -(2 * (p - c)) * moment μ f J G x +
    (p ^ 2 - c ^ 2) * evidence μ f J x + 0 * _ at h1
  rw [← hf.evidence_mul_post (G := G), ← hpd] at h1
  change evidence μ f J x * (p - c) ^ 2 ≤ moment μ f J (fun ω => (G ω - c) ^ 2) x
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
