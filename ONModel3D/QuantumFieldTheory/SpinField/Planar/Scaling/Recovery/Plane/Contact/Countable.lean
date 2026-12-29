module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Separable

/-! The exceptional parameters depend only on the limiting law
and the increasing planar family. No lattice realization is involved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Critical MeasureTheory Set TopologicalSpace Transport
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped ENNReal Topology

theorem countable_field : MeasurableSpace.CountablyGenerated (Field 2) :=
  Stress.Shear.Net.Law.countablyGenerated 2

theorem real_separable (μ : FieldLaw 2) : SeparableSpace (Lp ℝ 2 μ.toMeasure) := by
  let : SecondCountableTopology (Lp ℝ 2 μ.toMeasure) :=
    Stress.Shear.Net.Law.spaceSecondCountable μ
  infer_instance

abbrev window (μ : FieldLaw 2) (E : ℝ → Set ℂ) (t : ℝ) :=
  record μ.toMeasure (Footprint.J_le μ (E t))

def exceptional (μ : FieldLaw 2) (E : ℝ → Set ℂ) : Set ℝ :=
  {t | ¬ ∀ x : Lp ℝ 2 μ.toMeasure, ContinuousAt (fun s => (window μ E s).starProjection x) t}

theorem countable_exceptional (μ : FieldLaw 2) {E : ℝ → Set ℂ} (h : Monotone E) :
    (exceptional μ E).Countable := by
  let := real_separable μ
  have hm : Monotone (window μ E) :=
    fun _ _ h₁ => lpMeas_mono _ (Footprint.J_mono (h h₁))
  obtain ⟨B,hb,hc⟩ := jumps (P := window μ E) hm
  exact hb.mono fun t ht => Classical.byContradiction fun h' => ht (hc t h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
