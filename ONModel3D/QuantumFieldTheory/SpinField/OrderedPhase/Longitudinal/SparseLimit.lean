module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.LowPolynomial
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PosteriorFourth
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordNoise

/-! The sparse observation theorem of longitudinal-zero/sparse.md (1).
The sampling rate is t²/R². Every t is kept fixed while R = 2^n tends to
infinity. The posterior has a finite record alphabet at each scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β η t : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {P Q : Spin N → ℝ} {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem signal_mean_mem (ν : ProbabilityMeasure (SpinConfiguration N)) (hP : Continuous P)
    (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η)) :
    (∫ σ, P (σ 0) ∂ν.toMeasure) ∈ Set.Ioo (0:ℝ) 1 := by
  have hi := (hP.comp (continuous_apply (0 : Site))).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hl := integral_mono (integrable_const η) hi (fun x => (h (x 0)).1)
  have hu := integral_mono hi (integrable_const (1-η)) (fun x => (h (x 0)).2)
  simp only [integral_const,probReal_univ,one_smul,Function.comp_apply] at hl hu
  exact ⟨hη.trans_le hl,hu.trans_lt (sub_lt_self _ hη)⟩

theorem tendsto_cell_test (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hw : HasWave (encode N) ν W) (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P)
    (ho : ⟪W Q,W P⟫_ℝ = 0) (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η))
    (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : (Cell n → Record) → ℝ, (∀ ω, |g ω| ≤ 1) →
      |∫ σ, fullSample ν Q n σ * (∑ ω, cellWeight P t n σ ω * g ω) ∂ν.toMeasure| < ε := by
  let a := ∫ σ, P (σ 0) ∂ν.toMeasure
  let u : Signal (SpinConfiguration N) := fun n => cellSignal n P a
  have ha : a ∈ Set.Ioo (0:ℝ) 1 := signal_mean_mem ν hP.isPolynomial.continuous hη h
  obtain ⟨K,H⟩ := exists_highSignal he hβ hP.isPolynomial (a := a) rfl
  have hi : Set.Icc η (1-η) ⊆ Set.Icc (0:ℝ) 1 :=
    Set.Icc_subset_Icc hη.le (sub_le_self _ hη.le)
  have hu (n σ i) : a + (2:ℝ)^n * u n σ i ∈ Set.Icc 0 1 := by
    rw [show u n σ = cellSignal n P a σ from rfl,recover_cellSignal]
    exact hi (h _)
  have hv (j n σ i) := hi (projected_signal_mem h a j n σ i)
  have hc n := continuous_fullSample ν hQ.isPolynomial.continuous n
  obtain ⟨C,_,hC⟩ := exists_full_moment_bound he hβ hQ.isPolynomial
  have hb (j : ℕ) : ∃ D : ℝ, ∀ᶠ n in atTop,
      2 * (∫ σ, fullSample ν Q n σ ^ 2 ∂ν.toMeasure) +
        ∫ σ, ‖cellProjection n j (u n σ)‖ ^ 2 ∂ν.toMeasure ≤ D := by
    obtain ⟨D,_,hD⟩ := exists_coordinate_bound he hβ hP.isPolynomial j
    refine ⟨2*C+D,?_⟩
    filter_upwards [hD] with n hn
    simp_rw [norm_cellProjection]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC n).1 (by norm_num)) hn
  have hl := lowResponse_of_orthogonal hN hβ he hw hQ hP ho hη h ht (a := a) rfl
  have hresp := uniform_response H ha hu hv (fun n => (hc n).measurable)
    (fun n => ((hc n).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) hb hl ε hε
  filter_upwards [hresp] with n hn
  intro g hg
  have hu' := hn g hg
  simp only [weightedResponse,response,recover_cellSignal] at hu'
  exact hu'

theorem tendsto_cell_estimate_sq_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) (hw : HasWave (encode N) ν W)
    (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P) (ho : ⟪W Q,W P⟫_ℝ = 0)
    (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η)) (ht : 0 < t) :
    Tendsto (fun n => ∑ ω, mass ν.toMeasure (cellWeight P t n) ω *
      (estimate ν.toMeasure (cellWeight P t n) (fullSample ν Q n) ω)^2) atTop (𝓝 0) := by
  have hq n := continuous_fullSample ν hQ.isPolynomial.continuous n
  obtain ⟨C,_,hC⟩ := exists_full_moment_bound he hβ hQ.isPolynomial
  refine tendsto_estimate_sq_of_fourth ν (fun n => (hq n).measurable)
    (fun n => ((hq n).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    ⟨C,Eventually.of_forall fun n =>
      ⟨((hq n).pow 4).integrable_of_hasCompactSupport (.of_compactSpace _),(hC n).2⟩⟩
    (Eventually.of_forall fun n ω => (continuous_cellWeight hP.isPolynomial.continuous t n ω).measurable)
    ?_ (Eventually.of_forall (sum_cellWeight P t))
    (tendsto_cell_test hN hβ he hw hQ hP ho hη h ht)
  exact (tendsto_dyadic_side.eventually (eventually_ge_atTop t)).mono fun _ hn =>
    cellWeight_nonneg ht hn fun s =>
      Set.Icc_subset_Icc hη.le (sub_le_self _ hη.le) (h s)

theorem tendsto_cell_estimate_sq (hN : 4 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) (hw : HasWave (encode N) ν W)
    (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P) (ho : ⟪W Q,W P⟫_ℝ = 0)
    (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η)) (ht : 0 < t) :
    Tendsto (fun n => ∑ ω, mass ν.toMeasure (cellWeight P t n) ω *
      (estimate ν.toMeasure (cellWeight P t n) (fullSample ν Q n) ω)^2) atTop (𝓝 0) :=
  tendsto_cell_estimate_sq_of_two_le (by omega) hβ he hw hQ hP ho hη h ht

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
