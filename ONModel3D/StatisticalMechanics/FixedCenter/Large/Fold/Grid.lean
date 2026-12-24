module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Approximation of finitely many integrals over a product of compact spaces
by weighted sums over one common finite set of sample points. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open MeasureTheory

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem exists_index [Nonempty X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (I : X → Fin n) (p : Fin n → X), Measurable I ∧ ∀ x, dist (p (I x)) x < δ := by
  let e := TopologicalSpace.denseSeq X
  have hc : (Set.univ : Set X) ⊆ ⋃ k, Metric.ball (e k) δ := fun x _ => by
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x hδ
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) hc
  let n := s.sup id
  refine ⟨n + 1, fun x => Fin.ofNat (n + 1) (SimpleFunc.nearestPtInd e n x), fun k => e k,
    (measurable_of_countable (Fin.ofNat (n + 1))).comp (SimpleFunc.nearestPtInd e n).measurable,
    fun x => ?_⟩
  · have hv : ((Fin.ofNat (n + 1) (SimpleFunc.nearestPtInd e n x) : Fin (n + 1)) : ℕ) =
        SimpleFunc.nearestPtInd e n x :=
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le e n x))
    change dist (e (Fin.ofNat (n + 1) (SimpleFunc.nearestPtInd e n x) : Fin (n + 1))) x < δ
    rw [hv]
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hks, hx⟩ := Set.mem_iUnion.mp hk
    have h := SimpleFunc.edist_nearestPt_le e x (Finset.le_sup (f := id) hks : k ≤ n)
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
    exact h.trans_lt (by rw [dist_comm]; exact hx)

variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι] (μ : Measure X) [IsProbabilityMeasure μ]

theorem exists_grid (f : ι → (R → X) → ℂ) (hf : ∀ i, Continuous (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (w : Fin n → ℝ) (p : Fin n → X), (∀ j, 0 ≤ w j) ∧ ∀ i,
      ‖(∫ σ, f i σ ∂Measure.pi fun _ : R => μ) -
        ∑ τ : R → Fin n, ((∏ r, w (τ r) : ℝ) : ℂ) * f i (p ∘ τ)‖ ≤ ε := by
  have hne : Nonempty X := μ.nonempty_of_neZero
  have hF : UniformContinuous (fun σ i => f i σ) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_pi hf)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp hF ε hε
  obtain ⟨n, I, p, hI, hp⟩ := exists_index (X := X) hδ
  refine ⟨n, fun j => (μ.map I).real {j}, p, fun _ => measureReal_nonneg, fun i => ?_⟩
  have : IsProbabilityMeasure (μ.map I) := (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).mpr inferInstance
  let ν := Measure.pi fun _ : R => μ.map I
  have hm : (Measure.pi fun _ : R => μ).map (fun σ r => I (σ r)) = ν :=
    Measure.pi_map_pi (fun _ => hI.aemeasurable)
  have hs : (∑ τ : R → Fin n, ((∏ r, (μ.map I).real {τ r} : ℝ) : ℂ) * f i (p ∘ τ)) =
      ∫ σ, f i (fun r => p (I (σ r))) ∂Measure.pi fun _ : R => μ := by
    have h := integral_map (μ := Measure.pi fun _ : R => μ) (φ := fun σ r => I (σ r))
      (Measurable.of_eval fun r => hI.comp (measurable_pi_apply r)).aemeasurable
      (f := fun τ => f i (p ∘ τ)) (measurable_of_finite _).aestronglyMeasurable
    rw [hm, integral_fintype Integrable.of_finite] at h
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) h
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Complex.real_smul]
    rfl
  have hfm : Measurable (fun σ : R → X => f i (fun r => p (I (σ r)))) :=
    (measurable_of_finite (fun τ : R → Fin n => f i (p ∘ τ))).comp
      (Measurable.of_eval fun r => hI.comp (measurable_pi_apply r))
  have hi : Integrable (f i) (Measure.pi fun _ : R => μ) :=
    (hf i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd (σ : R → X) : ‖f i σ - f i (fun r => p (I (σ r)))‖ ≤ ε := by
    rw [← dist_eq_norm]
    refine (dist_le_pi_dist (fun i => f i σ) (fun i => f i fun r => p (I (σ r))) i).trans (hu ?_).le
    exact (dist_pi_lt_iff hδ).mpr fun r => by rw [dist_comm]; exact hp _
  have hj : Integrable (fun σ : R → X => f i (fun r => p (I (σ r)))) (Measure.pi fun _ : R => μ) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (∑ τ : R → Fin n, ‖f i (p ∘ τ)‖)
      (Filter.Eventually.of_forall fun σ => ?_)
    exact Finset.single_le_sum (f := fun τ : R → Fin n => ‖f i (p ∘ τ)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (fun r => I (σ r)))
  rw [hs, ← integral_sub hi hj]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hd)).trans_eq ?_
  rw [probReal_univ, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
