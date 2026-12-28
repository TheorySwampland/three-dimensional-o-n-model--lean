module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Control
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Tactic.Linarith

/-! The same probe realizes every magnetic cluster law at integer lengths.
Low-charge tests at those lengths remove all resonances before selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness

open Critical NonGaussian Filter MeasureTheory Thermal Selection
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2}

theorem realizes_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : Q ∈ clusterLaws ν S p ↔ ∃ u, Realizes ν S p u Q := by
  refine ⟨fun hQ => ?_, fun ⟨_, h⟩ => h.cluster⟩
  obtain ⟨v, hv, ht, hl⟩ := Equator.Law.reciprocal_cluster hν hS hp hQ
  obtain ⟨k, hk, hu⟩ := strictMono_subseq_of_tendsto_atTop ht
  have hpos (i) : 0 < (v ∘ k) i := hv (k i)
  exact ⟨_, hu, hpos, probe_limit_of_tendsto hν hS hp
    (vanishing_reciprocal hu hpos) (hl.comp hk.tendsto_atTop)⟩

/-- The heat exponent can vary between cluster laws. Each proposed low
character has its own two windows. -/
structure ThermalTests (ν : ProbabilityMeasure (SpinConfiguration 2))
    (S : LatticeFamily) (p : RealTest) (D : FieldLaw 2 → Set ℝ) : Prop where
  scaling : Thermal.Unit.OnClusters ν S p (Set.Iio (11 / 4))
  low : ∀ (u : ℕ → ℕ) (P : FieldLaw 2), Realizes ν S p u P →
    ∃ γ : ℝ, 1 / 2 < γ ∧ ∀ d ∈ D P, d < 6 * γ → LowTest (Thermal.Unit.T ν) u d

variable {D : FieldLaw 2 → Set ℝ} {r : FieldLaw 2 → ℕ}

theorem ThermalTests.gap (h : ThermalTests ν S p D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : Positive betaChi (Thermal.Unit.T ν) Thermal.m) (hQ : Q ∈ clusterLaws ν S p) :
    ∃ b : ℝ, 3 < b ∧ ∀ d ∈ D Q, b ≤ d := by
  obtain ⟨u, hu⟩ := (realizes_iff hν hS hp).mp hQ
  obtain ⟨γ, hγ, ht⟩ := h.low u Q hu
  have hT := Thermal.Unit.tendsto_T hν hS hp h.scaling
  exact ⟨6 * γ, by linarith only [hγ],
    fun d hd => (hu.energy hT h.scaling hm hγ ht d hd).1⟩

/-- Local constancy is required only for the magnetic multiplicity.
The physical characters may vary without a common labeling. -/
structure ChartTests (ν : ProbabilityMeasure (SpinConfiguration 2))
    (S : LatticeFamily) (p : RealTest) (D : FieldLaw 2 → Set ℝ)
    (r : FieldLaw 2 → ℕ) : Prop where
  upper : ∀ Q ∈ clusterLaws ν S p, 3 ∉ D Q →
    ∀ᶠ R in 𝓝[clusterLaws ν S p] Q, r R ≤ r Q
  chart : ∀ Q ∈ clusterLaws ν S p, 3 ∉ D Q →
    (∀ᶠ R in 𝓝[clusterLaws ν S p] Q, 3 ∉ D R ∧ r R = r Q) → HasChart ν S p Q

theorem select_of_mass (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ht : ThermalTests ν S p D) (hc : ChartTests ν S p D r)
    (hm : Positive betaChi (Thermal.Unit.T ν) Thermal.m) :
    ∃ P, HasFieldLimit atBot (law ν S (probeUnit ν S p)) P ∧ clusterLaws ν S p = {P} := by
  have clean (Q) (hQ : Q ∈ clusterLaws ν S p) : 3 ∉ D Q := by
    obtain ⟨b, hb, h⟩ := ht.gap hν hS hp hm hQ
    exact fun he => hb.not_ge (h 3 he)
  obtain ⟨u, Q, hu⟩ := exists_realization hν hS hp
  refine select_of_open_piece hν hS hp D r ⟨Q, hu.cluster, clean Q hu.cluster⟩ ?_ hc.chart
  intro P hP hne
  filter_upwards [self_mem_nhdsWithin, hc.upper P hP hne] with R hR hr
  exact ⟨clean R hR, hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness
