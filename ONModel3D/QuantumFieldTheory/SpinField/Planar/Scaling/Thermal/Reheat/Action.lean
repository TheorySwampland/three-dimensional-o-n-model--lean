module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnitude
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Dilation on the end of the heated orbit, before scale invariance.
The action uses the measured two-point function of each limit law.
The underlying weak topology suffices for continuity at fixed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Infrared (cluster zoom)
open Critical.Interaction (Scales)
open TopologicalSpace

variable {P Q : FieldLaw 2} {G : ℝ → ℝ} {η Δ : ℝ}

/-- Intrinsic logarithmic dilation at unit axial normalization. -/
def action (t : ℝ) (Y : FieldLaw 2) : FieldLaw 2 := flow Y (profile Y) t

theorem Orbit.trajectory (h : Orbit P G η) : Equator.Trajectory (zoom P G) (cluster P G) := by
  refine ⟨fun _ => Iff.rfl, fun S hS => ?_⟩
  obtain ⟨k, Y, hk, hl, _⟩ := h.extract (hS.eventually_gt_atTop 0)
  exact ⟨k, Y, hk, hl.1⟩

theorem Orbit.isCompact (h : Orbit P G η) : IsCompact (cluster P G) :=
  (Infrared.topology_of_trajectory h.trajectory).1

theorem Orbit.metrizable (h : Orbit P G η) : MetrizableSpace ↥(cluster P G) := by
  let f : FieldLaw 2 → ProbabilityMeasure (Fin (2 : ℕ+) × ℕ → ℝ) :=
    fun Y => Y.map OrderedPhase.fieldCoordinates
  have hc : Continuous f :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective f := fun _ _ he =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure he)
  have : CompactSpace ↥(cluster P G) := isCompact_iff_compactSpace.mp h.isCompact
  have hco : Continuous (f ∘ (Subtype.val : ↥(cluster P G) → FieldLaw 2)) :=
    hc.comp continuous_subtypeVal
  exact (hco.isClosedEmbedding (hi.comp Subtype.val_injective)).isEmbedding.metrizableSpace

theorem Orbit.invariant (h : Orbit P G η) (hQ : Q ∈ cluster P G) (t : ℝ) :
    action t Q ∈ cluster P G := by
  obtain ⟨s, hs, hl⟩ := h.realize hQ
  exact ⟨fun i => Real.exp (s i + t), Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right atTop t hs),
    (h.shift hl t).1⟩

theorem Orbit.action_zero (h : Orbit P G η) (hQ : Q ∈ cluster P G) : action 0 Q = Q := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨s, _, hl⟩ := h.realize hQ
  exact tendsto_nhds_unique (h.shift hl 0).1 (hl.1.congr fun i => by simp)

theorem Orbit.action_add (h : Orbit P G η) (hQ : Q ∈ cluster P G) (s t : ℝ) :
    action (s + t) Q = action s (action t Q) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨u, _, hl⟩ := h.realize hQ
  refine tendsto_nhds_unique (h.shift hl (s+t)).1 ?_
  exact (h.shift (s := fun i => u i + t) (h.shift hl t) s).1.congr
    fun i => by rw [add_assoc, add_comm t]

theorem Orbit.action_fixed (h : Orbit P G η) (hQ : Q ∈ cluster P G)
    (hs : Scales Q Δ) (t : ℝ) : action t Q = Q := by
  unfold action flow zoom
  rw [h.power hQ hs _ (Real.exp_pos t)]
  exact Infrared.zoom_fixed hs (Real.exp_pos t)

/-- Each bounded continuous test of the image can be read at shifted
times on every convergent sequence. The axial multiplier need not be
continuous as a function on the whole space of laws. -/
theorem Orbit.continuousOn_action (h : Orbit P G η) (t : ℝ) :
    ContinuousOn (action t) (cluster P G) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  intro Q hQ
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro w
  let F (Y : FieldLaw 2) := ∫ ω, w ω ∂Y.toMeasure
  have hc : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction w
  refine (Infrared.topology_of_trajectory h.trajectory).2 (F ∘ action t)
    (fun r => F (flow P G (Real.log r + t))) ?_ Q hQ
  intro S Y hS ht
  refine tendsto_of_subseq_tendsto fun ψ hψ => ?_
  let u := Real.log ∘ S ∘ ψ
  have he : Tendsto (flow P G ∘ u) atTop (𝓝 Y) := by
    refine (ht.comp hψ).congr' ?_
    filter_upwards [(hS.comp hψ).eventually_gt_atTop 0] with i hi
    change 0 < S (ψ i) at hi
    simp only [flow, u, Function.comp_apply, Real.exp_log hi]
  obtain ⟨k, Z, hk, hl, _⟩ := h.extract (R := Real.exp ∘ u)
    (Eventually.of_forall fun i => Real.exp_pos _)
  have hz : Z = Y := tendsto_nhds_unique hl.1 (he.comp hk.tendsto_atTop)
  subst Z
  exact ⟨k, (hc.tendsto _).comp (h.shift (s := u ∘ k) hl t).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
