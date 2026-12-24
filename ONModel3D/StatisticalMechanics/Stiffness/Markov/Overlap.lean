module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Side
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Posterior

/-! The pairing of two conditional means given the spins of one set. It is a
nonnegative form which grows with the set, and it is continuous in the law
as long as finitely many spins are given. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory CenterPlane
open scoped Topology

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {S U : Set Site}
  {F G : C(SpinConfiguration N,ℝ)}

/-- The mean product of the predictions of `F` and `G` from the spins of `S`. -/
def overlap (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site)
    (F G : C(SpinConfiguration N,ℝ)) : ℝ :=
  ∫ σ, given μ S F σ * given μ S G σ ∂μ.toMeasure

theorem memLp_given (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site)
    (F : C(SpinConfiguration N,ℝ)) : MemLp (given μ S F) 2 μ.toMeasure :=
  MemLp.of_bound integrable_condExp.aestronglyMeasurable ‖F‖ (abs_condExp_le S F)

theorem overlap_comm (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site)
    (F G : C(SpinConfiguration N,ℝ)) : overlap μ S F G = overlap μ S G F :=
  integral_congr_ae (.of_forall fun _ => mul_comm _ _)

theorem overlap_eq (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site)
    (F G : C(SpinConfiguration N,ℝ)) :
    overlap μ S F G = ∫ σ, F σ * given μ S G σ ∂μ.toMeasure := by
  refine Eq.trans ?_ (mean_mul S (integrable F μ) G).symm
  have h := mean_mul (μ := μ) S (F := given μ S F) integrable_condExp G
  have ht : μ.toMeasure[given μ S F | observed N S] = given μ S F :=
    condExp_of_stronglyMeasurable (observed_le N S) stronglyMeasurable_condExp integrable_condExp
  rwa [ht] at h

theorem overlap_self_nonneg (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site)
    (F : C(SpinConfiguration N,ℝ)) : 0 ≤ overlap μ S F F :=
  integral_nonneg fun _ => mul_self_nonneg _

/-- The Cauchy inequality for predictions. -/
theorem abs_overlap_le (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site)
    (F G : C(SpinConfiguration N,ℝ)) :
    |overlap μ S F G| ≤ √(overlap μ S F F) * √(overlap μ S G G) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.toMeasure) (p := 2) (q := 2)
    (f := fun σ => |given μ S F σ|) (g := fun σ => |given μ S G σ|)
    Real.HolderConjugate.two_two (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun _ => abs_nonneg _) (by rw [h2]; exact (memLp_given μ S F).abs)
    (by rw [h2]; exact (memLp_given μ S G).abs)
  simp only [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] at h
  simp only [overlap,← sq]
  refine le_trans ?_ h
  simp only [← abs_mul]
  exact abs_integral_le_integral_abs

/-- The gain of a prediction from more spins. -/
theorem integral_gain_sq (h : S ⊆ U) (F : C(SpinConfiguration N,ℝ)) :
    (∫ σ, (given μ U F σ - given μ S F σ) ^ 2 ∂μ.toMeasure) =
      overlap μ U F F - overlap μ S F F := by
  have hU := memLp_given μ U F
  have hS := memLp_given μ S F
  have h₁ : overlap μ S F F = ∫ σ, given μ U F σ * given μ S F σ ∂μ.toMeasure := by
    have ht : μ.toMeasure[given μ U F | observed N S] =ᵐ[μ.toMeasure] given μ S F :=
      condExp_condExp_of_le (observed_mono h) (observed_le N U)
    have h₂ := integral_mul_condExp (μ := μ.toMeasure) (F := given μ U F) (G := given μ S F)
      (U := S) integrable_condExp stronglyMeasurable_condExp (hU.integrable_mul hS)
    rw [h₂]
    refine integral_congr_ae ?_
    filter_upwards [ht] with σ hσ
    rw [hσ]
  have h₃ : (∫ σ, (given μ U F σ - given μ S F σ) ^ 2 ∂μ.toMeasure) =
      overlap μ U F F - 2 * (∫ σ, given μ U F σ * given μ S F σ ∂μ.toMeasure) +
        overlap μ S F F := by
    rw [← integral_const_mul]
    have hi₁ : Integrable (fun σ => given μ U F σ * given μ U F σ) μ.toMeasure :=
      hU.integrable_mul hU
    have hi₂ : Integrable (fun σ => 2 * (given μ U F σ * given μ S F σ)) μ.toMeasure :=
      (hU.integrable_mul hS).const_mul 2
    have hi₃ : Integrable (fun σ => given μ S F σ * given μ S F σ) μ.toMeasure :=
      hS.integrable_mul hS
    have hi : Integrable (fun σ => given μ U F σ * given μ U F σ -
        2 * (given μ U F σ * given μ S F σ)) μ.toMeasure := hi₁.sub hi₂
    rw [overlap,overlap,← integral_sub hi₁ hi₂,← integral_add hi hi₃]
    exact integral_congr_ae (.of_forall fun σ => by ring)
  linarith

/-- More spins give a better prediction. -/
theorem overlap_mono (h : S ⊆ U) (F : C(SpinConfiguration N,ℝ)) :
    overlap μ S F F ≤ overlap μ U F F :=
  sub_nonneg.mp ((integral_nonneg fun _ => sq_nonneg _).trans_eq (integral_gain_sq h F))

theorem given_sum (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site) {ι : Type*}
    [Fintype ι] (b : ι → ℝ) (F : ι → C(SpinConfiguration N,ℝ)) :
    given μ S (⇑(∑ a, b a • F a)) =ᵐ[μ.toMeasure] fun σ => ∑ a, b a * given μ S (F a) σ := by
  have h₁ : (⇑(∑ a, b a • F a) : SpinConfiguration N → ℝ) = ∑ a, b a • ⇑(F a) := by
    simp only [ContinuousMap.coe_sum,ContinuousMap.coe_smul]
  have h₂ : ∀ᵐ σ ∂μ.toMeasure, ∀ a, (μ.toMeasure[b a • ⇑(F a) | observed N S]) σ =
      b a * given μ S (F a) σ :=
    ae_all_iff.mpr fun a => condExp_smul (b a) (⇑(F a)) (observed N S)
  rw [given,h₁]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (f := fun a => b a • ⇑(F a))
    (fun a _ => (integrable (F a) μ).smul (b a)) (observed N S),h₂] with σ hσ ha
  rw [hσ,Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => ha a

theorem overlap_sum (μ : ProbabilityMeasure (SpinConfiguration N)) (S : Set Site) {ι : Type*}
    [Fintype ι] (b : ι → ℝ) (F : ι → C(SpinConfiguration N,ℝ)) :
    overlap μ S (∑ a, b a • F a) (∑ a, b a • F a) =
      ∑ a, ∑ a', b a * b a' * overlap μ S (F a) (F a') := by
  have hi (a a' : ι) : Integrable (fun σ => b a * b a' * (given μ S (F a) σ * given μ S (F a') σ))
      μ.toMeasure := ((memLp_given μ S (F a)).integrable_mul (memLp_given μ S (F a'))).const_mul _
  simp only [overlap,← integral_const_mul]
  rw [Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun a' _ => hi a a').symm,
    ← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => hi a a']
  refine integral_congr_ae ?_
  filter_upwards [given_sum μ S b F] with σ hσ
  rw [hσ,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

section Limit

variable {X ι : Type*} [TopologicalSpace X] {T : Finset Site}
  {κ : C(X × SpinConfiguration N × Pattern N T,ℝ)}

theorem tendsto_overlap (hκ : ∀ p, 0 < κ p) {l : Filter ι} {a : ι → X} {x : X}
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} (ha : Tendsto a l (𝓝 x))
    (hu : Tendsto u l (𝓝 μ)) (hr : ∀ᶠ i in l, Resampled (slice κ (a i)) (u i))
    (h : Resampled (slice κ x) μ) (F G : C(SpinConfiguration N,ℝ)) :
    Tendsto (fun i => overlap (u i) T F G) l (𝓝 (overlap μ T F G)) := by
  have he {y : X} {ρ : ProbabilityMeasure (SpinConfiguration N)} (hρ : Resampled (slice κ y) ρ) :
      overlap ρ T F G = ∫ σ, F σ * posterior (slice κ y) G ρ σ ∂ρ.toMeasure := by
    rw [overlap_eq]
    refine integral_congr_ae ?_
    filter_upwards [given_eq_posterior (fun p => hκ (y,p)) hρ G] with σ hσ
    exact congrArg (F σ * ·) hσ
  let H : C((X × ProbabilityMeasure (SpinConfiguration N)) × SpinConfiguration N,ℝ) :=
    ⟨fun p => F p.2 * posterior (slice κ p.1.1) G p.1.2 p.2,
      (F.continuous.comp continuous_snd).mul (continuous_posterior κ hκ G)⟩
  rw [he h]
  exact (tendsto_integral_joint (ha.prodMk_nhds hu) hu H).congr'
    (hr.mono fun i hi => (he hi).symm)

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
