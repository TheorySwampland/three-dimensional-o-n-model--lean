module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Step
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.Algebra.Monoid

/-! The posterior law of the binary reports is a tilt of the prior by a product of weights
of single signals. Every correlation inequality which holds for all such tilts holds at
every time of the protocol. See the clocks in non-gaussianity/positive/active.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {F G : Ω → ℝ}

open scoped Classical in
/-- The weight which the first `k` reports give to the signal at the site `x`. -/
def Protocol.weight (P : Protocol V K) (k : ℕ) (ξ : Record K) (x : V) (t : ℝ) : ℝ :=
  ∏ l : Fin K with l.val < k ∧ P.site l = x, (1 + P.gain l ξ * sign (ξ l) * t)

theorem Protocol.weight_continuous (k : ℕ) (ξ : Record K) (x : V) :
    Continuous (P.weight k ξ x) := by
  unfold Protocol.weight
  fun_prop

theorem Protocol.weight_pos (k : ℕ) (ξ : Record K) (x : V) {t : ℝ} (ht : |t| ≤ 1) :
    0 < P.weight k ξ x t := Finset.prod_pos fun l _ => (by norm_num : (0:ℝ) < 1/2).trans_le
  (factor_mem (P.nonneg l ξ) (P.le_half l ξ) ht (ξ l)).1

open scoped Classical in
omit [MeasurableSpace Ω] in
/-- The likelihood is a product of weights of single signals. -/
theorem Protocol.like_weight (k : ℕ) (ξ : Record K) (ω : Ω) : P.like q k ξ ω =
    ∏ x ∈ univ.image P.site, P.weight k ξ x (q x ω) := by
  rw [Protocol.like, ← Finset.prod_fiberwise_of_maps_to (t := univ.image P.site) (g := P.site)
    fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Protocol.weight, Finset.filter_filter]
  exact Finset.prod_congr rfl fun l hl => by rw [(Finset.mem_filter.mp hl).2.2]

variable [IsProbabilityMeasure μ]

/-- The conditional mean is the mean of the tilted prior. -/
theorem Protocol.cond_tilted (hq : Regular q μ) (hF : Integrable F μ) (k : ℕ) (ξ : Record K) :
    P.cond q μ k (fun _ => F) ξ =
      ∫ ω, F ω ∂(μ.tilted fun ω => Real.log (P.like q k ξ ω)) := by
  rw [P.cond_posterior hq hF, integral_tilted]
  simp only [Real.exp_log (P.like_pos hq k ξ _), smul_eq_mul]
  rw [div_eq_inv_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Protocol.mass]
  ring

/-- Nonnegative correlation under all positive continuous weights of single signals, without
division. -/
def Correlated (q : V → Ω → ℝ) (μ : Measure Ω) (F G : Ω → ℝ) : Prop :=
  ∀ (A : Finset V) (w : V → ℝ → ℝ), (∀ x, Continuous (w x)) →
    (∀ x, ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < w x t) →
      (∫ ω, (∏ x ∈ A, w x (q x ω)) * F ω ∂μ) * (∫ ω, (∏ x ∈ A, w x (q x ω)) * G ω ∂μ) ≤
        (∫ ω, ∏ x ∈ A, w x (q x ω) ∂μ) *
          ∫ ω, (∏ x ∈ A, w x (q x ω)) * (F ω * G ω) ∂μ

/-- A correlation inequality for all tilts holds at every time of the protocol. -/
theorem Correlated.cov_nonneg (h : Correlated q μ F G) (hq : Regular q μ)
    (hF : Integrable F μ) (hG : Integrable G μ) (hFG : Integrable (fun ω => F ω * G ω) μ)
    (P : Protocol V K) (k : ℕ) (ξ : Record K) : 0 ≤ P.cov q μ k F G ξ := by
  classical
  have h1 := h (univ.image P.site) (P.weight k ξ) (P.weight_continuous k ξ)
    fun x t ht => P.weight_pos k ξ x (abs_le.mpr ht)
  simp only [← P.like_weight, mul_comm (P.like q k ξ _)] at h1
  have h2 := P.mass_pos hq k ξ
  rw [Protocol.cov, P.cond_posterior hq hF, P.cond_posterior hq hG, P.cond_posterior hq hFG,
    sub_nonneg, div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h2) h2]
  have h3 := mul_le_mul_of_nonneg_right h1 h2.le
  change _ ≤ P.mass q μ k ξ * _ * P.mass q μ k ξ at h3
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
