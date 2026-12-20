module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CoordinateApproximation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.HighPolynomial
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.NetLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordExtension

/-! Low block responses for polynomial readings with zero cross coefficient.
The extension and finite net are used after the partition has been fixed,
as in longitudinal-zero/sparse.md, lines 74–87. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β η a t : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {P Q : Spin N → ℝ} {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem recover_cellSignal (P : Spin N → ℝ) (a : ℝ) (n : ℕ)
    (σ : SpinConfiguration N) (i : Cell n) :
    a + (2:ℝ)^n * cellSignal n P a σ i = P (σ (site n i)) :=
  signal_recover (by positivity : 0 < (2:ℝ)^n) a (fun k => P (σ (site n k))) i

theorem projected_signal_mem (h : ∀ s, P s ∈ Set.Icc η (1-η)) (a : ℝ) (j n : ℕ)
    (σ : SpinConfiguration N) (i : Cell n) :
    a + (2:ℝ)^n * cellProjection n j (cellSignal n P a σ) i ∈ Set.Icc η (1-η) :=
  cellProjection_mem j (by positivity) (fun k => by rw [recover_cellSignal]; exact h _) i

theorem uniform_observed_test (hN : 2 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hw : HasWave (encode N) ν W) (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P)
    (ho : ⟪W Q,W P⟫_ℝ = 0) (j : ℕ) (K : NNReal) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ H : EuclideanSpace ℝ (Cell j) → ℝ, (∀ x, |H x| ≤ 1) → LipschitzWith K H →
      |∫ σ, fullSample ν Q n σ * H (observedVector ν P n j σ) ∂ν.toMeasure| < ε := by
  obtain ⟨C,_,hC⟩ := exists_full_moment_bound he hβ hQ.isPolynomial
  obtain ⟨D,_,hD⟩ := exists_coordinate_bound he hβ hP.isPolynomial j
  have hz n := continuous_observedVector ν hP.isPolynomial.continuous n j
  have hb n := continuous_fullSample ν hQ.isPolynomial.continuous n
  refine uniform_lipschitz_limit (μ := ν.toMeasure) (C := max C D)
    (fun n => (hz n).measurable) (fun n => (hb n).measurable) ?_ ?_
    (fun _ => tendsto_observed_test hN hβ he hw hQ hP ho) hε
  · filter_upwards [hD] with n hn
    exact ⟨((hz n).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),
      hn.trans (le_max_right C D)⟩
  · exact Eventually.of_forall fun n =>
      ⟨((hb n).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),
        (hC n).1.trans (le_max_left C D)⟩

theorem lowResponse_of_orthogonal (hN : 2 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β ν) (hw : HasWave (encode N) ν W)
    (hQ : DegreeLE 4 Q) (hP : DegreeLE 4 P) (ho : ⟪W Q,W P⟫_ℝ = 0)
    (hη : 0 < η) (h : ∀ s, P s ∈ Set.Icc η (1-η)) (ht : 0 < t)
    (ha : a = ∫ σ, P (σ 0) ∂ν.toMeasure) :
    LowResponse ν (fullSample ν Q) (fun n => cellSignal n P a) a t := by
  subst a
  intro j ε hε
  have hu := uniform_observed_test hN hβ he hw hQ hP ho j (2 * Real.sqrt (2/η) * t).toNNReal hε
  filter_upwards [hu,tendsto_dyadic_side.eventually (eventually_ge_atTop t)] with n hn htn
  intro g hg
  obtain ⟨F,hF,hL,heq⟩ := exists_record_extension
    (u := fun σ => cellProjection n j (cellSignal n P (∫ τ, P (τ 0) ∂ν.toMeasure) σ))
    (z := observedVector ν P n j) hη ht htn (projected_signal_mem h _ j n)
    (fun _ _ => (dist_cellProjection n j _ _).le) g hg
  have hb := hn F hF hL
  simp_rw [heq] at hb
  exact hb

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
