module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Definition
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Choose

/-! Uniformization along the actual trajectory. A continuous profile
separating field laws suffices even when the ambient topology is not
first countable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Filter Set TopologicalSpace
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F K : Set X}

/-- One continuous distance with zero set exactly the fixed fields. -/
structure Gauge (F : Set X) where
  dist : X → ℝ
  continuous : Continuous dist
  nonneg : ∀ P, 0 ≤ dist P
  zero : ∀ P, dist P = 0 ↔ P ∈ F

theorem exists_gauge {Z : Type*} [TopologicalSpace Z] [MetrizableSpace Z]
    {z : X → Z} (hz : Continuous z) (hi : Function.Injective z) (hF : IsCompact F) :
    Nonempty (Gauge F) := by
  let := metrizableSpaceMetric Z
  rcases F.eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun _ => by simp [h]⟩
  refine ⟨fun P => Metric.infDist (z P) (z '' F), (Metric.continuous_infDist_pt _).comp hz,
    fun _ => Metric.infDist_nonneg, fun P => ?_⟩
  rw [← (hF.image hz).isClosed.mem_iff_infDist_zero (h.image z)]
  exact hi.mem_set_image

/-- Use a single neighborhood, a late threshold, and an upper bound
on a small parameter for all tests of a given kind. The chosen good
point may lie anywhere on the convergent sequence. -/
theorem Gauge.uniform (d : Gauge F) (hc : Trajectory Y K)
    {A : Type*} (time depth rate : A → ℝ) (valid good : A → Prop)
    (hd : ∀ a, valid a → depth a ≤ time a)
    (hr : ∀ a, valid a → 0 ≤ rate a)
    (hs : ∀ u : ℕ → A, (∀ i, valid (u i)) → Tendsto (depth ∘ u) atTop atTop →
      Tendsto (rate ∘ u) atTop (𝓝 0) →
      ∀ P ∈ F, Tendsto (Y ∘ time ∘ u) atTop (𝓝 P) → ∃ i, good (u i)) :
    ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ ∃ T ε : ℝ, 0 < ε ∧
      ∀ a, valid a → T ≤ depth a → rate a ≤ ε → Y (time a) ∈ U → good a := by
  by_contra! hn
  obtain ⟨ε, _, hε, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hb (n : ℕ) := hn {P | d.dist P < ε n} (isOpen_lt d.continuous continuous_const)
    (fun P hp => show d.dist P < ε n by rw [(d.zero _).mpr hp]; exact hε n)
    n (ε n) (hε n)
  choose a ha hlate hsmall hclose hbad using hb
  have hdepth : Tendsto (depth ∘ a) atTop atTop := tendsto_atTop_mono hlate
    tendsto_natCast_atTop_atTop
  have htime : Tendsto (time ∘ a) atTop atTop :=
    tendsto_atTop_mono (fun i => hd (a i) (ha i)) hdepth
  have hrate : Tendsto (rate ∘ a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => hr _ (ha i)) hsmall
  have hzero : Tendsto (d.dist ∘ Y ∘ time ∘ a) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => d.nonneg _) (fun i => (show d.dist (Y (time (a i))) < ε i from hclose i).le)
  obtain ⟨k, P, hk, hP⟩ := hc.compact _ htime
  have hk' := hk.tendsto_atTop
  have hf := (d.zero P).mp (tendsto_nhds_unique ((d.continuous.tendsto P).comp hP)
    (hzero.comp hk'))
  obtain ⟨i, hi⟩ := hs (a ∘ k) (fun i => ha (k i)) (hdepth.comp hk') (hrate.comp hk') P hf hP
  exact hbad (k i) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
