module

public import ONModel3D.StatisticalMechanics.ExternalField.Result
public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SiteMirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.BondMirror
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Link

/-! The state in a homogeneous field is the limit of the periodic states along
every sequence of quotients which separates finite sets. The dyadic and the
skew tori therefore supply its reflections in all planes normal to the axes
and to the diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter MeasureTheory PhaseDiagram
open ExternalField (selectedState selectedState_spec fieldGibbs_of_periodic_tendsto)
open QuantumFieldTheory.SpinField.Critical (axis_all_offsets diagonal_all_offsets
  cubic_of_tendsto skewProjection eventually_injOn_skew)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open scoped Topology

variable {N : ℕ+} {i : Fin N} {β h : ℝ}


/-- The state in the field `h` along the axis `i`. -/
abbrev fieldPhase (β : ℝ) (i : Fin N) (h : ℝ) : ProbabilityMeasure (SpinConfiguration N) :=
  selectedState N β (ExternalField.unit i) h

theorem tendsto_fieldPhase (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) {T : ℕ → Type}
    [∀ m, AddCommGroup (T m)] [∀ m, Fintype (T m)] {p : ∀ m, Site →+ T m}
    (hp : ∀ S : Finset Site, ∀ᶠ m in atTop, Set.InjOn (p m) (S : Set Site)) :
    Tendsto (fun m => fieldState β (p m) i h) atTop (𝓝 (fieldPhase β i h)) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun μ hμ => ?_
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have h1 := fieldGibbs_of_periodic_tendsto (fun S => (hp S).filter_mono hU) hu
  exact (selectedState_spec h2 hβ (ExternalField.unit i) hh).unique μ h1.1 h1.2

theorem tendsto_field_integral (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) {T : ℕ → Type}
    [∀ m, AddCommGroup (T m)] [∀ m, Fintype (T m)] {p : ∀ m, Site →+ T m}
    (hp : ∀ S : Finset Site, ∀ᶠ m in atTop, Set.InjOn (p m) (S : Set Site))
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Tendsto (fun m : ℕ => ∫ σ, F σ ∂(fieldState β (p m) i h).toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂(fieldPhase β i h).toMeasure)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_fieldPhase h2 hβ hh hp))
    (BoundedContinuousFunction.mkOfCompact ⟨F, hF⟩)

theorem isMirrored_fieldPhase (h2 : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 < h) :
    Twist.IsMirrored (fieldPhase β i h) := by
  have ht := (selectedState_spec h2 hβ (ExternalField.unit i) hh).stationary
  have hu := tendsto_fieldPhase (i := i) h2 hβ hh (p := dyadicProjection) eventually_injOn_dyadic
  have hc := cubic_of_tendsto hu (.of_forall fun k => Face.cubic_fieldState β k i h)
  refine ⟨ht, fun v => ?_, Twist.reflectionPositive_of (fun j => ?_) fun j k hjk ε hε => ?_⟩
  · rw [Twist.reflect_signed]
    exact hc _ _ fun l => by split_ifs <;> simp
  · exact axis_all_offsets ht hc j
      (Face.wholePlane_of_dyadic (φ := id) (h := fun _ => h) tendsto_id hu j)
      (Face.bondPlane_of_dyadic hβ.le i (φ := id) (h := fun _ => h) tendsto_id hu j)
  · have hd := tendsto_fieldPhase (i := i) h2 hβ hh (p := fun m => skewProjection m j k ε)
      (eventually_injOn_skew j k ε hjk hε)
    exact diagonal_all_offsets ht hc j k hjk ε hε
      (Face.diagonal_of_skew j k ε hjk hε (φ := id) (h := fun _ => h) tendsto_id hd)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
