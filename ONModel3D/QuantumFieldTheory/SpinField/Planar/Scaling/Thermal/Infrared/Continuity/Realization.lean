module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity.Test
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Diagonal selection in joint Hermite coordinates. Compactness of
the orbit supplies moment convergence, and injectivity identifies the
limiting law. No topology on individual moments is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open MeasureTheory TopologicalSpace

variable {P Q : FieldLaw 2} {G : ℝ → ℝ}

theorem realization (hx : Extracts P G) {F : ℝ → ℕ → ℝ → Prop}
    (h : ∀ U : Set (FieldLaw 2), IsOpen U → Q ∈ U → ∀ n : ℕ,
      ∃ (r : ℝ) (k : ℕ) (z : ℝ), 1 ≤ r ∧ n ≤ k ∧
        zoom P G (2^k * r) ∈ U ∧ F r k z) :
    ∃ (r : ℕ → ℝ) (k : ℕ → ℕ) (z : ℕ → ℝ), (∀ i, 1 ≤ r i) ∧ Tendsto k atTop atTop ∧
      HasFieldLimit atTop (zoom P G ∘ (fun i => 2^(k i) * r i)) Q ∧
      ∀ i, F (r i) (k i) (z i) := by
  let Z := ProbabilityMeasure (Fin (2 : ℕ+) × ℕ → ℝ)
  let f : FieldLaw 2 → Z := fun Y => Y.map OrderedPhase.fieldCoordinates
  have hc : Continuous f :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective f := fun _ _ he =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure he)
  let := metrizableSpaceMetric Z
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r k z hr hk hu hf using fun n =>
    h (f ⁻¹' Metric.ball (f Q) (ε n)) (Metric.isOpen_ball.preimage hc)
      (Metric.mem_ball_self (by unfold ε; positivity)) n
  have ht := tendsto_atTop_mono hk tendsto_id
  let S (i : ℕ) := (2:ℝ)^(k i) * r i
  have hS : Tendsto S atTop atTop := large hr ht
  have hm : Tendsto (f ∘ zoom P G ∘ S) atTop (𝓝 (f Q)) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun i => (Metric.mem_ball.mp (hu i)).le) he
  obtain ⟨φ,Y,_,hφ,hl,_⟩ := hx S hS
  have hY : Y = Q := hi (tendsto_nhds_unique ((hc.tendsto Y).comp hl.1)
    (hm.comp hφ.tendsto_atTop))
  subst Y
  exact ⟨r ∘ φ,k ∘ φ,z ∘ φ,fun i => hr (φ i),ht.comp hφ.tendsto_atTop,
    hl,fun i => hf (φ i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
