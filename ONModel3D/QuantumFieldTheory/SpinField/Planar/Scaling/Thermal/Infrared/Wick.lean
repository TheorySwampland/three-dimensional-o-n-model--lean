module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! Same-color pairing at an infrared endpoint. The spin temperature
may vary along the original sequence. The field multiplier changes
again at each magnification of the continuum field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter MeasureTheory NonGaussian NonGaussian.Pairing StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
  {G : ℝ → ℝ} {η : ℝ}

/-- Any positive unit is allowed on each lattice row. -/
theorem Infrared.wordBound {β : ℝ} (hβ : 0 ≤ β) (hi : Mesh.Input (XY.freeState β))
    (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing) :
    WordBound (law (XY.freeState β) S z a) := by
  let w := varianceUnit (XY.freeState β) hi.positive.twoPoint_nonneg
  rw [law_change _ hS w]
  exact Crossing.rescale_bound (lattice_wordBound hi.symmetric hi.positive
    (Bridge.freeState_opposite hβ) (lattice_scaled hS w) a)
    (div_pos (z a).property (w a).property).le

/-- First pass to the heated limit at each fixed scale, then take the
joint moment limit realizing the chosen endpoint. -/
theorem HeatedLimit.cluster_wordBound (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (ho : Reheat.Orbit P G η) (hY : Y ∈ Infrared.cluster P G) : WordBound Y := by
  obtain ⟨s, _, hl⟩ := ho.realize hY
  refine WordBound.of_tendsto hl (Eventually.of_forall fun i => ?_)
  have hs := Real.exp_pos (s i)
  refine WordBound.of_tendsto (Reheat.zoom_limit hS h hs (ho.strict.positive _ hs)) ?_
  filter_upwards [Reheat.eventually_band hT hq h.strict.tendsto_atTop,
    Reheat.eventually_input hT hq h.strict.tendsto_atTop] with j hj hi
  exact Infrared.wordBound ((half_pos NonGaussian.Threshold.betaChi_pos).le.trans hj.1) hi hS _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
