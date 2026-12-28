module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Positive

/-!
# Weak disappearance of the signed signal

Compactness is applied separately to the positive and negative images.
The characteristic tests identify their two limits on any converging
ultrafilter. This turns the oscillatory tests into arbitrary bounded
continuous readings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

open Metric
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {S : SpinConfiguration 2 → (Fin m → ℝ)} {B : ℝ}

theorem part_compact (m : ℕ) (hB : 0 ≤ B) :
    ∃ K : Set (FiniteMeasure (Fin m → ℝ)), IsCompact K ∧
      ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) {X : Observable}
        (hX : IsBoundedObservable X) {S : SpinConfiguration 2 → (Fin m → ℝ)},
        Continuous S → (∫ σ, |X σ| * momentWeight S σ ∂ν.toMeasure) ≤ B → part ν hX S ∈ K := by
  let A : ℝ≥0 := ⟨B, hB⟩
  let u (n : ℕ) : ℝ≥0 := A * (1 / (n + 1))
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero] using!
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).const_mul A
  let L (n : ℕ) := closedBall (0 : Fin m → ℝ) (n + 1)
  have hk (n) : IsCompact (L n) := isCompact_closedBall _ _
  refine ⟨_, isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le A hu hk
    (.inl inferInstance), fun ν X hX S hs hb => ?_⟩
  constructor
  · apply NNReal.coe_le_coe.mp
    simpa only [FiniteMeasure.mass, div_one] using!
      part_size hX hs hb MeasurableSet.univ zero_lt_one (fun x _ =>
        le_add_of_nonneg_right (sq_nonneg _))
  intro n
  apply NNReal.coe_le_coe.mp
  have hr : 0 < (n : ℝ) + 1 := by positivity
  have hp := part_size hX hs hb (hk n).measurableSet.compl hr
  have he (x) (hx : x ∈ (L n)ᶜ) : (n : ℝ) + 1 ≤ 1 + ‖x‖ ^ 2 := by
    have h := lt_of_not_ge (mt mem_closedBall.mpr hx)
    rw [dist_zero_right] at h
    nlinarith [sq_nonneg (‖x‖ - 1)]
  simpa only [u, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add,
    NNReal.coe_natCast, ← mul_div_assoc, mul_one] using! hp he

variable {P : ℕ → Observable} {Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)}

/-- Oscillatory tests on all real linear combinations of the table rows. -/
def Oscillatory (ν : ProbabilityMeasure (SpinConfiguration 2)) (P : ℕ → Observable)
    (Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)) : Prop :=
  ∀ L : StrongDual ℝ (Fin m → ℝ), Tendsto
    (fun k => ∫ σ, P k σ • Complex.exp ((L (Y k σ) : ℂ) * Complex.I) ∂ν.toMeasure)
      atTop (𝓝 0)

theorem Oscillatory.weak (h : Oscillatory ν P Y)
    (hP : ∀ k, IsBoundedObservable (P k)) (hY : ∀ k, Continuous (Y k))
    (hB : 0 ≤ B) (hb : ∀ᶠ k in atTop,
      (∫ σ, |P k σ| * momentWeight (Y k) σ ∂ν.toMeasure) ≤ B)
    (f : (Fin m → ℝ) →ᵇ ℝ) :
    Tendsto (fun k => ∫ σ, P k σ * f (Y k σ) ∂ν.toMeasure) atTop (𝓝 0) := by
  obtain ⟨K, hK, hk⟩ := part_compact m hB
  let μ := fun k => part ν (hP k) (Y k)
  let η := fun k => part ν (negative_bounded (hP k)) (Y k)
  have hμ : ∀ᶠ k in atTop, μ k ∈ K := hb.mono fun k h => hk ν _ (hY k) h
  have hη : ∀ᶠ k in atTop, η k ∈ K := by
    filter_upwards [hb] with k he
    apply hk ν _ (hY k)
    simpa only [Pi.neg_apply, abs_neg] using he
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  have hl {r : ℕ → FiniteMeasure (Fin m → ℝ)} (hr : ∀ᶠ k in atTop, r k ∈ K) :
      ∃ q, Tendsto r (U : Filter ℕ) (𝓝 q) := by
    have he : Tendsto r (U : Filter ℕ) (𝓟 K) :=
      tendsto_principal.mpr (hr.filter_mono hU)
    obtain ⟨q, _, hq⟩ := hK.ultrafilter_le_nhds (U.map r) he
    exact ⟨q, hq⟩
  obtain ⟨q, hq⟩ := hl hμ
  obtain ⟨q', hq'⟩ := hl hη
  have he : q.toMeasure = q'.toMeasure := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let g := BoundedContinuousFunction.probCharDual L
    have hu := ((FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hq g).sub
      ((FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hq' g)
    exact sub_eq_zero.mp (tendsto_nhds_unique hu (((h L).mono_left hU).congr
      fun k => (part_sub ν (hP k) (hY k) g).symm))
  have hu := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hq f).sub
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hq' f)
  rw [he, sub_self] at hu
  exact hu.congr fun k => part_sub ν (hP k) (hY k) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
