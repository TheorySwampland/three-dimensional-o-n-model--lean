module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Profile
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Order.Compact

/-! Selection of a moving energy in Ir4 (1). Use nearest points in
the joint Hermite coordinates. The laws on the strong dual themselves
need not be metrizable. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Critical.Interaction Filter MeasureTheory TopologicalSpace
open scoped Topology

/-- All infrared limit laws, before choosing an energy or dimension. -/
def cluster (P : FieldLaw 2) (G : ℝ → ℝ) : Set (FieldLaw 2) :=
  {Q | ∃ S : ℕ → ℝ, Tendsto S atTop atTop ∧ Tendsto (zoom P G ∘ S) atTop (𝓝 Q)}

/-- The magnetic compactness and scale invariance used in Ir1. The
dimension can vary from one converging subsequence to another. -/
def Extracts (P : FieldLaw 2) (G : ℝ → ℝ) : Prop :=
  ∀ S : ℕ → ℝ, Tendsto S atTop atTop →
    ∃ (φ : ℕ → ℕ) (Q : FieldLaw 2) (Δ : ℝ), StrictMono φ ∧
      HasFieldLimit atTop (zoom P G ∘ S ∘ φ) Q ∧ Scales Q Δ ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun i => G (t * S (φ i)) / G (S (φ i))) atTop (𝓝 (t^(-2*Δ)))

variable {P : FieldLaw 2} {G : ℝ → ℝ}

theorem Extracts.trajectory (h : Extracts P G) : Equator.Trajectory (zoom P G) (cluster P G) := by
  refine ⟨fun _ => Iff.rfl, fun S hS => ?_⟩
  obtain ⟨φ, Q, _, hφ, hl, _⟩ := h S hS
  exact ⟨φ, Q, hφ, hl.1⟩

/-- Select nearby actual limit laws simultaneously at all radii. -/
theorem Extracts.near (h : Extracts P G) :
    ∃ q : ℝ → FieldLaw 2, (∀ s, q s ∈ cluster P G) ∧
      ∀ (S : ℕ → ℝ) (Q : FieldLaw 2), Tendsto S atTop atTop →
        Tendsto (zoom P G ∘ S) atTop (𝓝 Q) → Tendsto (q ∘ S) atTop (𝓝 Q) := by
  let Z := ProbabilityMeasure (Fin (2 : ℕ+) × ℕ → ℝ)
  let f : FieldLaw 2 → Z := fun Y => Y.map OrderedPhase.fieldCoordinates
  have hc : Continuous f :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective f := fun _ _ he =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure he)
  let := metrizableSpaceMetric Z
  have hm (s : ℝ) : ∃ Y ∈ cluster P G, ∀ X ∈ cluster P G,
      dist (f (zoom P G s)) (f Y) ≤ dist (f (zoom P G s)) (f X) := by
    obtain ⟨_, ⟨Y, hY, rfl⟩, hu⟩ := (h.trajectory.compact_image hc).exists_isMinOn
      (h.trajectory.nonempty.image f) (continuous_const.dist continuous_id).continuousOn
    exact ⟨Y, hY, fun X hX => hu ⟨X, hX, rfl⟩⟩
  choose q hq hn using hm
  refine ⟨q, hq, fun S Q hS ht => ?_⟩
  have hQ : Q ∈ cluster P G := ⟨S, hS, ht⟩
  have hf := (hc.tendsto Q).comp ht
  have hqf : Tendsto (f ∘ q ∘ S) atTop (𝓝 (f Q)) := by
    apply hf.congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => hn (S i) Q hQ)
      (tendsto_iff_dist_tendsto_zero.mp hf)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro F
  let test (Y : FieldLaw 2) := ∫ ω, F ω ∂Y.toMeasure
  have hc' : Continuous test := ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
  exact h.trajectory.transfer hc hi (f := test) (g := test ∘ zoom P G)
    (fun _ Y _ hy => (hc'.tendsto Y).comp hy) (fun i => hq (S i)) hqf

/-- A continuous energy on the limit laws gives one bounded moving
weight function with the correct limit at *every* fixed multiplier. -/
theorem Extracts.choose (h : Extracts P G) (hG : ∀ s, 0 < s → 0 < G s)
    {E : FieldLaw 2 → ℝ} (hc : ContinuousOn E (cluster P G))
    (he : ∀ Q ∈ cluster P G, E Q ≤ 11/4) :
    ∃ d : ℝ → ℝ, (∀ s, d s ≤ 11/4) ∧ Compact P G d ∧
      ∀ (S : ℕ → ℝ) (Q : FieldLaw 2) (Δ e : ℝ), Limit P G d S Q Δ e → e = E Q := by
  obtain ⟨q, hq, hv⟩ := h.near
  have hu (S : ℕ → ℝ) (Q : FieldLaw 2) (hS : Tendsto S atTop atTop)
      (ht : Tendsto (zoom P G ∘ S) atTop (𝓝 Q)) :
      Tendsto (fun i => E (q (S i))) atTop (𝓝 (E Q)) :=
    (hc Q ⟨S, hS, ht⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hv S Q hS ht, Eventually.of_forall fun i => hq (S i)⟩)
  refine ⟨E ∘ q, fun s => he _ (hq s), fun S hS => ?_, fun S Q _ _ hl =>
    tendsto_nhds_unique hl.energy.current (hu S Q hl.large hl.field.1)⟩
  obtain ⟨φ, Q, Δ, hφ, hl, hscale, hratio⟩ := h S hS
  have ht := hS.comp hφ.tendsto_atTop
  refine ⟨φ, Q, Δ, E Q, hφ, ht, hl, hratio, fun t h₀ => ?_⟩
  exact hu (fun i => t * S (φ i)) Q (ht.const_mul_atTop h₀)
    (zoom_limit_fixed hG ht hl.1 hscale h₀ (hratio t h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
