module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Local magnetic information on an arbitrary region

The tests vanish pointwise off the region. In particular an exterior
record can use tests with unbounded support. Its pullback to the
lattice reads only spin variables in the same physical region.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior

open Critical Scaling MeasureTheory QFTInfra.Foundation

abbrev Window (U : Set (Point 2)) := {f : SpinTest 2 // ∀ x ∉ U, f x = 0}

def record (U : Set (Point 2)) (ω : Field 2) (f : Window U) := ω f.val

@[instance_reducible] def information (U : Set (Point 2)) : MeasurableSpace (Field 2) :=
  MeasurableSpace.comap (record U) inferInstance

variable {U V : Set (Point 2)} {X : Field 2 → ℝ} {S : LatticeFamily}

theorem measurable_record (U : Set (Point 2)) : Measurable (record U) :=
  Measurable.of_eval fun f => (continuous_eval_const f.val).measurable

theorem information_le (U : Set (Point 2)) :
    information U ≤ (inferInstance : MeasurableSpace (Field 2)) :=
  (measurable_record U).comap_le

theorem evaluate {f : SpinTest 2} (hf : ∀ x ∉ U, f x = 0) :
    Measurable[information U] (fun ω : Field 2 => ω f) :=
  (measurable_pi_apply (⟨f,hf⟩ : Window U)).comp (comap_measurable (record U))

theorem supported {f : SpinTest 2} (hf : tsupport ⇑f ⊆ U) :
    Measurable[information U] (fun ω : Field 2 => ω f) :=
  evaluate fun _ hx => Function.notMem_support.mp fun h => hx (hf (subset_tsupport _ h))

theorem information_mono (h : U ⊆ V) : information U ≤ information V := by
  let _ : MeasurableSpace (Field 2) := information V
  apply Measurable.comap_le
  exact Measurable.of_eval fun f => evaluate fun x hx => f.property x fun hu => hx (h hu)

theorem local_lattice (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (hX : Measurable[information U] X) :
    DependsOn (fun σ => X ((z a).val • S a σ)) (location a ⁻¹' U) := by
  intro σ τ he
  apply hX.factorsThrough
  funext f
  apply ((lattice_scaled hS z a).2 σ f.val).unique
  apply ((lattice_scaled hS z a).2 τ f.val).congr_fun
  intro x
  by_cases hx : location a x ∈ U
  · rw [he x hx]
  have hz := f.property (location a x) hx
  unfold location at hz
  simp [hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior
end
