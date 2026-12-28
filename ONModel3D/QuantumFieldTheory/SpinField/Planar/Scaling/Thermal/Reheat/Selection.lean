module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Extract
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Moment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Selection of a fine lattice diagonal for a prescribed sequence
of physical observations. The threshold in each row is fixed before
the diagonal is chosen. Further eventual row tests can therefore be
retained without changing the limiting law or its mixed moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open TopologicalSpace

variable {X : ℕ → ℕ → FieldLaw 2} {Y : ℕ → FieldLaw 2} {P : FieldLaw 2} {D : ℝ}

/-- Weak convergence of the physical fields and common box bounds
give joint moment convergence on every sufficiently fine diagonal. -/
theorem Upper.diagonal (hu : ∀ i, ∀ᶠ j in atTop, Upper (X i j) D)
    (hl : ∀ i, Tendsto (X i) atTop (𝓝 (Y i))) (ht : Tendsto Y atTop (𝓝 P)) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ j in atTop, good i j) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → HasFieldLimit atTop (fun i => X i (v i)) P := by
  let Z := ProbabilityMeasure (Fin (2 : ℕ+) × ℕ → ℝ)
  let f : FieldLaw 2 → Z := fun W => W.map OrderedPhase.fieldCoordinates
  have hc : Continuous f :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective f := fun _ _ he =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure he)
  let := metrizableSpaceMetric Z
  let ε (i : ℕ) := 1 / (i + 1 : ℝ)
  let good (i j : ℕ) := Upper (X i j) D ∧ dist (f (Y i)) (f (X i j)) ≤ ε i
  refine ⟨good, fun i => ?_, fun v hv => ?_⟩
  · have hε : 0 < ε i := by unfold ε; positivity
    have hp := ((hc.tendsto _).comp (hl i)).dist (tendsto_const_nhds (x := f (Y i)))
    rw [dist_self] at hp
    filter_upwards [hu i, hp.eventually_le_const hε] with j hj hd
    exact ⟨hj, (dist_comm _ _).trans_le hd⟩
  have hv' (i) := (hv i).1
  let W (i) := X i (v i)
  have hf : Tendsto (f ∘ W) atTop (𝓝 (f P)) := by
    apply ((hc.tendsto P).comp ht).congr_dist
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hv i).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hw : Tendsto W atTop (𝓝 P) := by
    refine tendsto_of_subseq_tendsto fun a ha => ?_
    obtain ⟨k, Q, hk, hQ⟩ := Upper.extract (X := W ∘ a) (fun i => hv' (a i))
    have he : Q = P := hi (tendsto_nhds_unique ((hc.tendsto Q).comp hQ.1)
      (hf.comp (ha.comp hk.tendsto_atTop)))
    exact ⟨k, he ▸ hQ.1⟩
  exact hasFieldLimit_of_even_moments hw fun i n g => ⟨_, fun j => (hv' j).even i n g⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
