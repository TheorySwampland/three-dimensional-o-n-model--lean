module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Projection
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Vector readings of one spin, embedding/polynomial.md, lines 90–98.
The proof of Infrared.exists_centered_subseq uses only continuity of
the reading and covariance under translation of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Filter MeasureTheory Infrared
open scoped Topology InnerProductSpace

variable {N M : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
  {Q : Spin N → SpinSpace M}

def evaluate (Q : Spin N → SpinSpace M) (f : Source M) (σ : SpinConfiguration N) : ℝ :=
  pair f (fun x => Q (σ x))

def center (μ : ProbabilityMeasure (SpinConfiguration N)) (Q : Spin N → SpinSpace M)
    (f : Source M) (σ : SpinConfiguration N) : ℝ :=
  evaluate Q f σ - ∫ τ, evaluate Q f τ ∂μ.toMeasure

theorem continuous_evaluate (hQ : Continuous Q) (f : Source M) : Continuous (evaluate Q f) :=
  continuous_finsetSum f.support fun x _ =>
    continuous_const.inner (𝕜 := ℝ) (hQ.comp (continuous_apply x))

theorem continuous_center (μ : ProbabilityMeasure (SpinConfiguration N)) (hQ : Continuous Q)
    (f : Source M) : Continuous (center μ Q f) :=
  (continuous_evaluate hQ f).sub continuous_const

theorem evaluate_dependsOn (Q : Spin N → SpinSpace M) (f : Source M) :
    DependsOn (evaluate Q f) (f.support : Set Site) := by
  intro σ τ h
  unfold evaluate pair
  exact Finsupp.sum_congr fun x hx => by simp only [h x hx]

theorem evaluate_relocate (Q : Spin N → SpinSpace M) (a : Site) (f : Source M)
    (σ : SpinConfiguration N) :
    evaluate Q (relocate a f) σ = evaluate Q f (shift a σ) :=
  pair_relocate a f (fun x => Q (σ x))

theorem evaluate_sum {I : Type*} (Q : Spin N → SpinSpace M) (S : Finset I)
    (g : I → Source M) (σ : SpinConfiguration N) :
    evaluate Q (∑ i ∈ S, g i) σ = ∑ i ∈ S, evaluate Q (g i) σ :=
  pair_sum S g _

theorem evaluate_add (Q : Spin N → SpinSpace M) (f g : Source M) (σ : SpinConfiguration N) :
    evaluate Q (f + g) σ = evaluate Q f σ + evaluate Q g σ :=
  map_add (pairLinear (fun x => Q (σ x))) f g

theorem evaluate_sub (Q : Spin N → SpinSpace M) (f g : Source M) (σ : SpinConfiguration N) :
    evaluate Q (f - g) σ = evaluate Q f σ - evaluate Q g σ :=
  map_sub (pairLinear (fun x => Q (σ x))) f g

theorem evaluate_smul (Q : Spin N → SpinSpace M) (c : ℝ) (f : Source M)
    (σ : SpinConfiguration N) :
    evaluate Q (c • f) σ = c * evaluate Q f σ :=
  map_smul (pairLinear (fun x => Q (σ x))) c f

theorem exists_center_subseq (he : IsErgodicGibbsState β μ) (hQ : Continuous Q) (f : Source M) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ σ ∂μ.toMeasure,
      Tendsto (fun n => evaluate Q (laplace (potential (u n) f)) σ)
        atTop (𝓝 (center μ Q f σ)) := by
  let F (g : Source M) : C(SpinConfiguration N,ℝ) := ⟨_,continuous_evaluate hQ g⟩
  have hstep (g : Source M) :
      markov he.2.1 (ContinuousMap.toLp 2 μ.toMeasure ℝ (F g)) =
        ContinuousMap.toLp 2 μ.toMeasure ℝ (F (heat g)) := by
    apply markov_toLp
    intro σ
    simp only [F, ContinuousMap.coe_mk, heat_shift, evaluate_add, evaluate_smul,
      evaluate_sum, evaluate_relocate, one_div]
  have hpow (n : ℕ) :
      (markov he.2.1 ^ n) (ContinuousMap.toLp 2 μ.toMeasure ℝ (F f)) =
        ContinuousMap.toLp 2 μ.toMeasure ℝ (F ((heat ^ n) f)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' heat, mul_apply_eq_comp, mul_apply_eq_comp, ih, hstep]
  have ht := tendsto_markov_pow he (F f)
  simp_rw [hpow] at ht
  obtain ⟨u,hu,hl⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨u,hu,?_⟩
  have ha (n : ℕ) : ContinuousMap.toLp 2 μ.toMeasure ℝ (F ((heat ^ (u n)) f))
      =ᵐ[μ.toMeasure] evaluate Q ((heat ^ (u n)) f) := ContinuousMap.coeFn_toLp _ _
  have hb := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ.toMeasure
    (ContinuousMap.const (SpinConfiguration N) (∫ σ, F f σ ∂μ.toMeasure))
  filter_upwards [hl, ae_all_iff.mpr ha, hb] with σ hσ hea heb
  rw [heb, ContinuousMap.const_apply] at hσ
  simp only [laplace_potential, evaluate_sub, center]
  exact tendsto_const_nhds.sub (hσ.congr' (Eventually.of_forall hea))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
