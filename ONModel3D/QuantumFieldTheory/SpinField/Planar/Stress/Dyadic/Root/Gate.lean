module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Nets

/-! The Palm law viewed on the original full space of plans. At most
one mark of the chosen color lands in the origin cell. Conditioning on
its presence is therefore exactly counting and dividing by the intensity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

variable (N : Nets)

/-- Event on which there is a mark of color b in the origin cell. -/
def gate (b : Bool) : Set Sample :=
  {ω | ∃ i : Site, N.anchor ω (b,i) = 0}

def intensity (b : Bool) : ℝ := (N.k : ℝ) ^ 3 * (N.length b)⁻¹ ^ 3

theorem intensity_pos (b : Bool) : 0 < N.intensity b := (N.originLaw b).positive

theorem measurable_gate (b : Bool) : MeasurableSet (N.gate b) := by
  rw [gate,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun (N.measurable_anchor (b,i)) measurable_const

theorem mem_gate (b : Bool) (ω : Sample) :
    ω ∈ N.gate b ↔ ((N.labels ω 0).filter (fun i => i.1 = b)).Nonempty := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(b,i), Finset.mem_filter.mpr ⟨(N.mem_labels _ _ _).mpr hi,rfl⟩⟩
  · rintro ⟨⟨a,i⟩,hi⟩
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    change a = b at he
    subst a
    exact ⟨i,(N.mem_labels _ _ _).mp hi⟩

theorem gate_mass (b : Bool) :
    law.toMeasure (N.gate b) = ENNReal.ofReal (N.intensity b) := by
  have he := ((N.originLaw b).integral (integrable_const (1 : ℝ))).2
  have ha (ω : Sample) :
      (∑ _ ∈ (N.labels ω 0).filter (fun i => i.1 = b), (1 : ℝ)) =
        (N.gate b).indicator (fun _ => (1 : ℝ)) ω := by
    simp only [Set.indicator, N.mem_gate,N.select_labels]
    unfold single Frame.cellLabels
    dsimp only
    split <;> simp
  simp only [ha] at he
  rw [integral_indicator (N.measurable_gate b),setIntegral_const, integral_const,
    probReal_univ, one_smul, smul_eq_mul, mul_one, mul_one] at he
  rw [← show law.toMeasure.real (N.gate b) = N.intensity b from he,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

def palmLaw (b : Bool) : ProbabilityMeasure Sample :=
  ⟨(ENNReal.ofReal (N.intensity b))⁻¹ • law.toMeasure.restrict (N.gate b), by
    constructor
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,N.gate_mass,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (N.intensity_pos b)).ne'
        ENNReal.ofReal_ne_top]⟩

def changes (W : Grid.Window) (ν : Grid.Law) (p : Part) (b : Bool)
    (ω : Sample) (u : Site) : Observable :=
  ((N.overlay W ν p).update b).stage.incoming ω u

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
