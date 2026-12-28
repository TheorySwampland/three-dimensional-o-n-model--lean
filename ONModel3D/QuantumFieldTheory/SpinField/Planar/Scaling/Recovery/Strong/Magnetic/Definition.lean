module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Record

/-! # Compactly supported magnetic tests on a region

A field record retains each spin test whose closed support is compact
and contained in the region. In particular, the tests for the reference
cube are exactly those satisfying `Inside`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Magnetic

open Critical Scaling MeasureTheory Filter QFTInfra.Foundation

abbrev Window (U : Set (Point 2)) :=
  {f : SpinTest 2 // HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ U}

def record (U : Set (Point 2)) (ω : Field 2) (f : Window U) : ℝ := ω f.val

@[instance_reducible] def info (U : Set (Point 2)) : MeasurableSpace (Field 2) :=
  MeasurableSpace.comap (record U) inferInstance

variable {U V : Set (Point 2)} {S : LatticeFamily} {X : Field 2 → ℝ}

theorem measurable_record (U : Set (Point 2)) : Measurable (record U) :=
  Measurable.of_eval fun f => (continuous_eval_const f.val).measurable

theorem info_le (U : Set (Point 2)) :
    info U ≤ (inferInstance : MeasurableSpace (Field 2)) :=
  (measurable_record U).comap_le

theorem evaluate {f : SpinTest 2} (hc : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ U) :
    Measurable[info U] (fun ω : Field 2 => ω f) :=
  (measurable_pi_apply (⟨f,hc,hs⟩ : Window U)).comp (comap_measurable (record U))

theorem info_mono (h : U ⊆ V) : info U ≤ info V := by
  let _ : MeasurableSpace (Field 2) := info V
  apply Measurable.comap_le
  exact Measurable.of_eval fun f => evaluate f.property.1 (f.property.2.trans h)

theorem le_exterior (U : Set (Point 2)) : info U ≤ Smooth.Exterior.information U := by
  let _ : MeasurableSpace (Field 2) := Smooth.Exterior.information U
  apply Measurable.comap_le
  exact Measurable.of_eval fun f => Smooth.Exterior.supported f.property.2

theorem local_lattice (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (hX : Measurable[info U] X) :
    DependsOn (fun σ => X ((z a).val • S a σ)) (location a ⁻¹' U) :=
  Smooth.Exterior.local_lattice hS z a (hX.mono (le_exterior U) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Magnetic
end
