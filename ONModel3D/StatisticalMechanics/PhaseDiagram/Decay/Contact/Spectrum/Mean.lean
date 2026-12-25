module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Balance
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Complex means under the Gibbs law of a finite graph: linearity, the common
rotation of all spins and differentiation in a real or complex parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum

open MeasureTheory
open StatisticalMechanics.LeeYang (prior partition partition_pos)
open LayerBridge.Capacity (exchange continuous_exchange)
open Product (rotateAll)

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {H : (I → Spin N) → ℝ}
  {F G : (I → Spin N) → ℂ}

/-- The complex mean with the weight `exp H`. -/
def cmean (H : (I → Spin N) → ℝ) (F : (I → Spin N) → ℂ) : ℂ :=
  (∫ σ, F σ * (Real.exp (H σ) : ℂ) ∂prior I N) / (partition H : ℂ)

theorem integrable (hF : Continuous F) : Integrable F (prior I N) :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [Fintype I] in
theorem continuous_weight (hH : Continuous H) (hF : Continuous F) :
    Continuous fun σ => F σ * (Real.exp (H σ) : ℂ) :=
  hF.mul (Complex.continuous_ofReal.comp hH.rexp)

theorem cmean_re (hH : Continuous H) (hF : Continuous F) :
    (cmean H F).re = LeeYang.mean H fun σ => (F σ).re := by
  have h := integral_re (integrable (continuous_weight hH hF))
  simp only [RCLike.re_to_complex, Complex.re_mul_ofReal] at h
  rw [cmean, Complex.div_ofReal_re, ← h, LeeYang.mean]

theorem integral_gibbs (F : (I → Spin N) → ℂ) : ∫ σ, F σ ∂gibbs H = cmean H F := by
  rw [gibbs, integral_tilted, cmean, ← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Complex.real_smul, Complex.ofReal_div]
  rw [LeeYang.partition]
  ring

theorem corr_gibbs (F : (I → Spin N) → ℂ) : corr (gibbs H) F = (cmean H F).re := by
  rw [corr, integral_gibbs]

theorem cmean_add (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) :
    cmean H (fun σ => F σ + G σ) = cmean H F + cmean H G := by
  simp only [cmean, add_mul]
  rw [integral_add (integrable (continuous_weight hH hF)) (integrable (continuous_weight hH hG)),
    add_div]

theorem cmean_const_mul (H : (I → Spin N) → ℝ) (c : ℂ) (F : (I → Spin N) → ℂ) :
    cmean H (fun σ => c * F σ) = c * cmean H F := by
  simp only [cmean, mul_assoc, integral_const_mul, mul_div_assoc]

theorem cmean_sum {A : Type*} (S : Finset A) (hH : Continuous H) {T : A → (I → Spin N) → ℂ}
    (hT : ∀ a, Continuous (T a)) :
    cmean H (fun σ => ∑ a ∈ S, T a σ) = ∑ a ∈ S, cmean H (T a) := by
  simp only [cmean, Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => integrable (continuous_weight hH (hT a)), Finset.sum_div]

theorem cmean_rotate {u v : E → I} {J : E → ℝ} (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hF : Continuous F) :
    cmean (exchange u v J) (fun σ => F (rotateAll U σ)) = cmean (exchange u v J) F := by
  have hH := continuous_exchange (u := u) (v := v) (J := J) N
  have hr : Continuous (rotateAll (I := I) U) := continuous_pi fun x =>
    (rotateSpin U).continuous.comp (continuous_apply x)
  have hI : Continuous fun σ => -Complex.I * F σ := continuous_const.mul hF
  apply Complex.ext
  · have h := cmean_re hH (hF.comp hr)
    simp only [Function.comp_def] at h
    rw [h, cmean_re hH hF]
    exact Product.mean_rotateAll U (Complex.continuous_re.comp hF)
  · have h := Product.mean_rotateAll (u := u) (v := v) (J := J) U (Complex.continuous_re.comp hI)
    have h' := cmean_re hH (hI.comp hr)
    have h'' := cmean_re hH hI
    simp only [Function.comp_def] at h h'
    rw [← h', ← h'', cmean_const_mul, cmean_const_mul] at h
    simpa using h

/-- Differentiation under the mean along a real or complex parameter. -/
theorem hasDerivAt_cmean {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] (hH : Continuous H)
    {A B : 𝕜 → (I → Spin N) → ℂ} (hA : Continuous fun p : 𝕜 × (I → Spin N) => A p.1 p.2)
    (hB : Continuous fun p : 𝕜 × (I → Spin N) => B p.1 p.2)
    (hd : ∀ t σ, HasDerivAt (fun s => A s σ) (B t σ) t) (t : 𝕜) :
    HasDerivAt (fun s => cmean H (A s)) (cmean H (B t)) t := by
  have hw : Continuous fun σ => (Real.exp (H σ) : ℂ) := Complex.continuous_ofReal.comp hH.rexp
  have hB' : Continuous fun p : 𝕜 × (I → Spin N) => B p.1 p.2 * (Real.exp (H p.2) : ℂ) :=
    hB.mul (hw.comp continuous_snd)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn
    hB'.continuousOn
  have hs (s : 𝕜) : Continuous fun σ => A s σ * (Real.exp (H σ) : ℂ) :=
    (hA.comp (Continuous.prodMk_right s)).mul hw
  have hs' (s : 𝕜) : Continuous fun σ => B s σ * (Real.exp (H σ) : ℂ) :=
    (hB.comp (Continuous.prodMk_right s)).mul hw
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := prior I N) (x₀ := t)
    (F := fun s σ => A s σ * (Real.exp (H σ) : ℂ)) (F' := fun s σ => B s σ * (Real.exp (H σ) : ℂ))
    (s := Metric.ball t 1) (bound := fun _ => M) (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s => (hs s).aestronglyMeasurable) (integrable (hs t))
    (hs' t).aestronglyMeasurable
    (.of_forall fun σ s hs => hM (s, σ) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ _⟩)
    (integrable_const _) (.of_forall fun σ s _ => (hd s σ).mul_const _)).2
  exact h.div_const _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Spectrum
end
