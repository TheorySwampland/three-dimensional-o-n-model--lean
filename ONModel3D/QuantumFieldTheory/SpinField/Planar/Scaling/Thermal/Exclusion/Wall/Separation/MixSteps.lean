module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mixture

/-! Pass from per-charge finite approximations to one approximation
of the entire countable mixture. The finite list is independent of
the lattice point and of the test of the full table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}

variable {Γ : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {w : ProbabilityMeasure Γ} {V : ι → Γ → ProbabilityMeasure Spin}

theorem mix_partial (w : ProbabilityMeasure Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset Γ, ∀ (V : Γ → ProbabilityMeasure Spin) (X : Reading), Valid X →
      |(∫ σ, X σ ∂mix w V) -
        ∫ σ, X σ ∂(∑ k ∈ s, w.toMeasure {k} • (V k).toMeasure)| < ε := by
  let c := fun k => w.toMeasure.real {k}
  have hc := mix_summable w
  have he : (∑' k, c k) - ε < ∑' k, c k := sub_lt_self _ hε
  obtain ⟨s,hs⟩ := (hc.hasSum.eventually_const_lt he).exists
  refine ⟨s,fun V X hx => ?_⟩
  let Z := fun k => c k * ∫ σ, X σ ∂(V k).toMeasure
  have hz : Summable Z := hc.of_norm_bounded (mix_bound w V hx)
  have ha := hz.sum_le_tsum s (fun k _ =>
    mul_nonneg measureReal_nonneg (integral_nonneg fun σ => (hx.2 σ).1))
  have hb := (hc.sub hz).sum_le_tsum s (fun k _ =>
    sub_nonneg.mpr ((le_abs_self _).trans (mix_bound w V hx k)))
  change (∑ k ∈ s, (c k - Z k)) ≤ ∑' k, (c k - Z k) at hb
  rw [Finset.sum_sub_distrib,(show Summable c from hc).tsum_sub hz] at hb
  rw [mix_integral w V hx,integral_finsetSum_measure (fun k _ =>
    (hx.int _).smul_measure (measure_ne_top w.toMeasure {k}))]
  simp only [integral_smul_measure,smul_eq_mul]
  change |(∑' k, Z k) - ∑ k ∈ s, Z k| < ε
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  change (∑' k, c k) - ε < ∑ k ∈ s, c k at hs
  change (∑ k ∈ s, c k) - ∑ k ∈ s, Z k ≤ (∑' k, c k) - ∑' k, Z k at hb
  linarith only [hs,hb]

theorem StepDensity.mixture [∀ i, IsFiniteMeasure (ρ i)]
    (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hv : ∀ k, StepDensity h l j g B D ρ (fun i => (V i k).toMeasure)) :
    StepDensity h l j g B D ρ (fun i => mix w (V i)) := by
  intro δ hd
  obtain ⟨s,hs⟩ := mix_partial w (half_pos hd)
  let W := fun k i => w.toMeasure {k} • (V i k).toMeasure
  have : ∀ k i, IsFiniteMeasure (W k i) :=
    fun k i => (V i k).toMeasure.smul_finite (measure_ne_top w.toMeasure {k})
  have ht : ∀ k, StepDensity h l j g B D ρ (W k) := fun k => (hv k).weight (hw k)
  obtain ⟨C,hc,m,hm,he⟩ := StepDensity.sum ht s _ (half_pos hd)
  refine ⟨C,hc,m,hm,?_⟩
  filter_upwards [he] with i hi
  refine ⟨hi.1,hi.2.1,fun X hx hx' => ?_⟩
  exact (abs_sub_le ..).trans_lt ((add_lt_add (hs (V i) X hx)
    (hi.2.2 X hx hx')).trans_eq (add_halves δ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
