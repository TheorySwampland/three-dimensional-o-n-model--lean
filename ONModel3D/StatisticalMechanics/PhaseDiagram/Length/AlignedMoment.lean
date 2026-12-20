module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AngleLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Zonal

/-! The one-site charge comparison for aligned updates, charge-axis.md,
lines 50–57. The radius is retained in the conditional readings before
Jensen is applied to the original distribution of environments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Amplitude (alignedExterior circleLaw alignedUpdate inside length length_nonneg length_le)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem continuous_integral_aligned_circleLaw (hij : i ≠ j) (β : ℝ) (D : Finset Site)
    {F : (↥D → Circle) → ℝ} (hF : Continuous F) :
    Continuous fun U : Record i j =>
      ∫ z, F z ∂(circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure := by
  let Z := ↥D → Circle
  let W (U : Record i j) := XY.angleWeight (XY.bondCharge D) (Amplitude.coupling β D (length U)) 1
  have hr (x : Site) : Continuous fun p : Record i j × Z => length p.1 x :=
    ((continuous_apply x).comp (Amplitude.continuous_length i j)).comp continuous_fst
  have hw : Continuous W.uncurry := by
    refine Continuous.rexp (continuous_finsetSum _ fun e _ => ?_)
    exact ((hr e.val.1).mul (hr (target e.val)) |>.const_mul β).mul
      ((XY.realTest (XY.bondCharge D e) 1).continuous.comp continuous_snd)
  have hc (f : Record i j → Z → ℝ) (hf : Continuous f.uncurry) :
      Continuous fun U => ∫ z, f U z ∂XY.product (↥D) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product (↥D)) hf isCompact_univ
  simp only [integral_circleLaw_aligned, XY.angleAverage, XY.partition]
  exact (hc (fun U z => F z * W U z) ((hF.comp continuous_snd).mul hw)).div (hc W hw)
    (fun U => (XY.partition_pos _ _ _).ne')

def alignedMoment (hij : i ≠ j) (β : ℝ) (D : Finset Site) (x : ↥D) (l : ℕ)
    (U : Record i j) : ℝ :=
  ∫ z, ((z x : ℂ) ^ l).re ∂(circleLaw hij β (alignedExterior hij U) (inside D U)).toMeasure

theorem continuous_alignedMoment (hij : i ≠ j) (β : ℝ) (D : Finset Site) (x : ↥D) (l : ℕ) :
    Continuous (alignedMoment hij β D x l) :=
  continuous_integral_aligned_circleLaw hij β D
    (Complex.continuous_re.comp ((continuous_subtypeVal.comp (continuous_apply x)).pow l))

theorem integral_harmonic_alignedUpdate (hij : i ≠ j) (β : ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site) (x : ↥D) (l : ℕ) :
    (∫ σ, harmonic i j l (σ x.val).val ∂(alignedUpdate hij β D μ).toMeasure) =
      ∫ σ, length (pr i j σ) x.val ^ l * alignedMoment hij β D x l (pr i j σ) ∂μ.toMeasure := by
  let H (σ : SpinConfiguration N) := harmonic i j l (σ x.val).val
  have hc : Continuous H := (continuous_harmonic i j l).comp (continuous_spin N x.val)
  rw [Amplitude.integral_alignedUpdate hij β D μ hc]
  apply integral_congr_ae
  filter_upwards with σ
  let U := pr i j σ
  let τ := alignedExterior hij U
  change Amplitude.regenerate hij β D U τ H = length U x.val ^ l * alignedMoment hij β D x l U
  rw [Amplitude.regenerate, ← Amplitude.integral_circleLaw, alignedMoment, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have he : Amplitude.updateSample hij τ (inside D U) z x.val =
      Charge.joinSpin hij (U x.val, z x) := dite_eq_left x.property
  change (Charge.coord i j (Amplitude.updateSample hij τ (inside D U) z x.val) ^ l).re = _
  rw [he, Charge.coord_joinSpin, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

theorem alignedUpdate_charge (hij : i ≠ j) (hβ : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (D : Finset Site) (hx : (0 : Site) ∈ D)
    {l : ℕ} (hl : 0 < l) :
    let ν := alignedUpdate hij β D μ
    0 ≤ magnetization ν i ∧
      (magnetization ν i) ^ (l ^ 2) ≤ ∫ σ, harmonic i j l (σ 0).val ∂ν.toMeasure := by
  let x : ↥D := ⟨0, hx⟩
  let r (σ : SpinConfiguration N) := length (pr i j σ) 0
  let A (n : ℕ) (σ : SpinConfiguration N) := alignedMoment hij β D x n (pr i j σ)
  have hr : Continuous r :=
    ((continuous_apply 0).comp (Amplitude.continuous_length i j)).comp (continuous_pr i j)
  have ha (n : ℕ) : Continuous (A n) :=
    (continuous_alignedMoment hij β D x n).comp (continuous_pr i j)
  have hb (σ : SpinConfiguration N) :
      A 1 σ ∈ Set.Icc (0 : ℝ) 1 ∧ A l σ ∈ Set.Icc (0 : ℝ) 1 ∧ A 1 σ ^ (l ^ 2) ≤ A l σ := by
    simpa only [A, alignedMoment, pow_one] using aligned_circleLaw_site hij hβ D (pr i j σ) x l
  have hm : magnetization (alignedUpdate hij β D μ) i =
      ∫ σ, r σ * A 1 σ ∂μ.toMeasure := by
    rw [magnetization_apply]
    have he (v : SpinSpace N) : harmonic i j 1 v = v i := by simp [harmonic]
    simpa only [he, pow_one] using integral_harmonic_alignedUpdate hij β μ D x 1
  dsimp only
  rw [hm, integral_harmonic_alignedUpdate hij β μ D x l]
  refine ⟨integral_nonneg (fun σ => mul_nonneg (length_nonneg _ _) (hb σ).1.1), ?_⟩
  exact integral_charge_bound μ.toMeasure hr.measurable (ha 1).measurable (ha l).measurable
    (ae_of_all _ fun _ => ⟨length_nonneg _ _, length_le _ _⟩) (ae_of_all _ fun σ => (hb σ).1)
    (ae_of_all _ fun σ => (hb σ).2.1) hl (ae_of_all _ fun σ => (hb σ).2.2)

theorem alignedCluster_charge (hij : i ≠ j) (hβ : 0 ≤ β)
    (μ : ProbabilityMeasure (SpinConfiguration N)) {ι : Type*} {f : Filter ι}
    {D : ι → Finset Site} (hx : ∀ᶠ a in f, (0 : Site) ∈ D a)
    {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hc : MapClusterPt ν f (fun a => alignedUpdate hij β (D a) μ))
    {l : ℕ} (hl : 0 < l) :
    0 ≤ magnetization ν i ∧
      (magnetization ν i) ^ (l ^ 2) ≤ ∫ σ, harmonic i j l (σ 0).val ∂ν.toMeasure := by
  have hm : Continuous fun ρ : ProbabilityMeasure (SpinConfiguration N) => magnetization ρ i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_magnetization N)
  let H : C(SpinConfiguration N, ℝ) :=
    ⟨_, (continuous_harmonic i j l).comp (continuous_spin N 0)⟩
  have hs := (isClosed_le (continuous_const (y := (0 : ℝ))) hm).inter
    (isClosed_le (hm.pow (l ^ 2)) (ProbabilityMeasure.continuous_integral_continuousMap H))
  exact hs.mem_of_mapClusterPt hc (hx.mono fun a ha => alignedUpdate_charge hij hβ μ (D a) ha hl)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
