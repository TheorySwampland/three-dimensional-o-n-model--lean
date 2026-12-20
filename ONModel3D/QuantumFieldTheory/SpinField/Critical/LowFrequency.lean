module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Euclidean

/-! The finite trigonometric polynomial version of the low-frequency
estimate in continuity/endpoint.md. It passes to weak limits, and suffices
for all signed Schwartz tests of every field limit in the same units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {C δ : ℝ} {hg : ∀ x, 0 ≤ spinTwoPoint ν x}
  {a : ℕ → Spacing} {μ : FieldLaw N} {F : Spacing → SpinConfiguration N → Field N}

/-- Restrict Parseval to the ball of radius r. Only finite lattice
quadratic forms occur, so the law need not have summable correlations. -/
def LowFrequencyBound (ν : ProbabilityMeasure (SpinConfiguration N)) (C δ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (S : Finset Site) (c : Site → ℝ) (r : ℝ), 0 < r → r ≤ δ →
    susceptibility ν n * windowMass r (frequencyPolynomial S c) ≤
      C * (1 + ((n : ℝ)*r)^2) * spinForm ν S c

theorem continuous_spinForm (N : ℕ+) (S : Finset Site) (c : Site → ℝ) :
    Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) => spinForm ν S c :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_spinTwoPoint _ _).const_mul _

theorem lowFrequencyBound_of_tendsto {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} (hu : Tendsto u l (𝓝 ν))
    (h : ∀ᶠ j in l, LowFrequencyBound (u j) C δ) : LowFrequencyBound ν C δ := by
  intro n hn S c r hr hd
  exact le_of_tendsto_of_tendsto
    ((((continuous_susceptibility N n).tendsto ν).comp hu).mul_const _)
    ((((continuous_spinForm N S c).tendsto ν).comp hu).const_mul _)
    (h.mono fun _ hj => hj n hn S c r hr hd)

theorem LowFrequencyBound.finite (h : LowFrequencyBound ν C δ) (hC : 0 < C)
    (hν : IsCriticalSpinState ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    {b : Spacing} (hb : b.val ≤ 1) {R : ℝ} (hR : 0 < R) (hd : b.val * R ≤ δ)
    (i : Fin N) (f : RealTest) (S : Finset Site) :
    windowMass R (finiteTransform b f S) ≤ C * (1+R^2) * (N : ℝ) *
      (∫ σ, (cutoff ν b i f S σ)^2 ∂ν.toMeasure) := by
  let n := meshRadius b
  let c := sampleCoeff ν b f
  have hb' : 0 < b.val := b.property
  have hn := meshRadius_mul_le_one hb
  have h1 : (n : ℝ) * (b.val * R) ≤ R := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hR.le hn
  have h2 : 0 ≤ spinForm ν S c := by
    rw [← lpNorm_weightedSpin_sq hν.stationary]
    exact sq_nonneg _
  have h3 : C * (1 + ((n : ℝ) * (b.val * R))^2) ≤ C * (1+R^2) :=
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) h1 2)) hC.le
  rw [windowMass_finiteTransform hg,hν.integral_cutoff_sq,mul_assoc _ (N : ℝ),
    mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
  refine (mul_le_of_le_one_left
    (mul_nonneg (susceptibility_pos hg _).le (windowMass_nonneg _ _))
    (pow_le_one₀ (by positivity) hn)).trans ?_
  exact (h n (meshRadius_pos b) S c _ (mul_pos hb' hR) hd).trans
    (mul_le_mul_of_nonneg_right h3 h2)

theorem LowFrequencyBound.sampled (h : LowFrequencyBound ν C δ) (hC : 0 < C)
    (hν : IsCriticalSpinState ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    {b : Spacing} (hb : b.val ≤ 1) {R : ℝ} (hR : 0 < R) (hd : b.val * R ≤ δ)
    (i : Fin N) (f : RealTest) :
    windowMass R (sampledTransform b f) ≤ C * (1+R^2) * (N : ℝ) *
      (∫ σ, (F b σ (componentTest i f))^2 ∂ν.toMeasure) := by
  have ht := ((tendsto_cutoff_pair hF b i f f).comp box_tendsto).const_mul (C * (1+R^2) * (N : ℝ))
  simp only [Function.comp_apply, ← sq] at ht
  exact windowMass_le_of_tendsto (continuous_sampledTransform b f)
    (fun j => continuous_finiteTransform b f (box j))
    (fun ξ => (tendsto_finiteTransform b f ξ).comp box_tendsto)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) ht
    (Eventually.of_forall fun _ => h.finite hC hν hg hb hR hd i f _)

theorem LowFrequencyBound.limit (h : LowFrequencyBound ν C δ) (hC : 0 < C) (hδ : 0 < δ)
    (hν : IsCriticalSpinState ν) (hF : IsLatticeField (varianceUnit ν hg) F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    {R : ℝ} (hR : 0 < R) (i : Fin N) (f : RealTest) :
    windowMass R (windowTransform f) ≤ C * (1+R^2) * (N : ℝ) *
      (∫ ω, (ω (componentTest i f))^2 ∂μ.toMeasure) := by
  have hb : Tendsto (fun j => (a j).val * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto (fun j => (a j).val) atTop (𝓝 0) from ha).mul_const R
  refine windowMass_le_of_tendsto (continuous_windowTransform f)
    (fun j => continuous_sampledTransform (a j) f) (tendsto_sampledTransform ha f)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    ((hF.power_tendsto hl _ 2).const_mul _) ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one ha,hb.eventually_le_const hδ]
    with j hj hj'
  exact h.sampled hC hν hF hj hR hj' i f

/-- No positivity of the test, compact support, or nonzero mean of the
test is required. The radius is selected after the limiting law. -/
theorem LowFrequencyBound.nondegenerate (h : LowFrequencyBound ν C δ)
    (hC : 0 < C) (hδ : 0 < δ) (hν : IsCriticalSpinState ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) : IsNondegenerate μ := by
  refine ⟨hF.centered_limit hν hl,fun i f hf => ?_⟩
  obtain ⟨R,hR,hr⟩ := exists_windowMass_pos hf
  exact pos_of_mul_pos_right (hr.trans_le (h.limit hC hδ hν hF ha hl hR i f)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
