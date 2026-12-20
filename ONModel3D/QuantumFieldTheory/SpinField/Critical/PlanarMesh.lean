module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Equator
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutThreshold
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.MeshLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarState

/-! The two-component periodic charge bound supplies both the full
Euclidean mesh estimates and the record-scale growth at the same
critical state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter StatisticalMechanics.PhaseDiagram

theorem dyadicPairBound_two : DyadicPairBound (N := 2) 0 1 :=
  fun _ hβ => Eventually.of_forall fun k =>
    Charge.torus_pair_bound_two (by decide) rfl hβ.le (dyadicProjection k)

theorem planar_reflected_input : ReflectedSpinInput XY.criticalState.val := by
  have hb := criticalBeta_pos 2
  have ht := (uniqueIsotropic_two hb).tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := criticalBeta 2)) eventually_injOn_dyadic
  obtain ⟨hs,hg,_⟩ := isotropicState_spec 2 (criticalBeta 2)
  rw [XY.critical_stationary_unique hs hg] at ht
  exact reflectedSpinInput_of_periodic planar_critical_input.1 planar_critical_input.2.2
    (by decide) (Eventually.of_forall fun _ => hb.le) ht (dyadicPairBound_two _ hb)

theorem planar_linear (r : ℕ) :
    2 / (12 * Real.exp 2 * criticalBeta 2) * r ≤ susceptibility XY.criticalState.val r := by
  obtain ⟨hs,hg,_⟩ := isotropicState_spec 2 (criticalBeta 2)
  have h := Cut.critical_linear (by decide) dyadicPairBound_two
    (uniqueIsotropic_two (criticalBeta_pos 2)) r
  rw [XY.critical_stationary_unique hs hg] at h
  simpa using h

theorem planar_mesh :
    ∃ (z : Spacing → Spacing) (F : Spacing → SpinConfiguration 2 → Field 2),
      IsLatticeField z F ∧ ∀ a : ℕ → Spacing, Vanishing a →
        ∃ (k : ℕ → ℕ) (μ : FieldLaw 2) (M : MomentFamily 2),
          StrictMono k ∧ JointMeshLimit XY.criticalState.val F (a ∘ k) μ M :=
  planar_reflected_input.arbitrary_mesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
