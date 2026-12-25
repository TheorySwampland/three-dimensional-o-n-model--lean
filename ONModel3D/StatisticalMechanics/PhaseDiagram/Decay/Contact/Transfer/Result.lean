module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Transfer.Pull
public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit

/-! From finite ferromagnetic graphs to a boundary state, along the dyadic tori. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open Filter MeasureTheory
open LayerBridge.Capacity (exchange)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The periodic law is the Gibbs law of its bonds. -/
theorem torus_gibbs {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) :
    (torusLaw N β p).toMeasure = gibbs (exchange (N := N) (fun e : T × Fin 3 => e.1)
      (fun e => e.1 + p (Pi.single e.2 1)) fun _ => β) := by
  have he : exchange (N := N) (fun e : T × Fin 3 => e.1)
      (fun e => e.1 + p (Pi.single e.2 1)) (fun _ => β) = fun η => β * torusEnergy p η := by
    funext η
    simp only [exchange, torusEnergy, Fintype.sum_prod_type, Finset.mul_sum]
  rw [he]
  rfl

theorem torus_pull {T : Type} [AddCommGroup T] [Fintype T] (β : ℝ) (p : Site →+ T) :
    Pull p (torusState N β p).toMeasure (gibbs (exchange (N := N) (fun e : T × Fin 3 => e.1)
      (fun e => e.1 + p (Pi.single e.2 1)) fun _ => β)) := by
  intro F hF
  rw [← torus_gibbs, corr, corr]
  refine congrArg _ ?_
  have hp : Continuous fun η : T → Spin N => (η ∘ p : SpinConfiguration N) :=
    continuous_pi fun x => continuous_apply (p x)
  exact integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable

/-- The dyadic tori approach a boundary state. -/
theorem state_near (h : Threshold.BoundaryState β ν) :
    Near atTop (fun n => (torusState N β (dyadicProjection n)).toMeasure) ν.toMeasure := by
  have hu : UniqueIsotropic N β := fun μ hμ μ' hμ' =>
    (h.unique μ hμ.1 hμ.2.1).trans (h.unique μ' hμ'.1 hμ'.2.1).symm
  have ht : Tendsto (fun n => torusState N β (dyadicProjection n)) atTop (𝓝 ν) := by
    rw [hu.eq h.stationary h.gibbs h.isotropic]
    exact hu.tendsto_torus tendsto_const_nhds eventually_injOn_dyadic
  intro F hF
  have hc : Continuous fun σ : SpinConfiguration N => (F σ).re := Complex.continuous_re.comp hF
  have hi (m : ProbabilityMeasure (SpinConfiguration N)) :
      corr m.toMeasure F = ∫ σ, (F σ).re ∂m.toMeasure :=
    (integral_re (hF.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  simp only [hi]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht)
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)

/-- The spectral bounds of a boundary state. -/
theorem state_bounds (hs : Spectral N) (h : Threshold.BoundaryState β ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ∀ S : Finset Site,
      Bounds C ν.toMeasure i j k S := by
  classical
  obtain ⟨C, hC, hb⟩ := hs
  exact ⟨C, hC, fun i j k hij hik hjk S => .of_near (state_near h) (.of_forall fun n =>
    (torus_pull β (dyadicProjection n)).bounds
      (hb _ _ _ _ _ (fun _ => h.pos.le) i j k hij hik hjk _))⟩

/-- The contact comparison of a boundary state. -/
theorem state_contact (hs : Split N) (h : Threshold.BoundaryState β ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ∀ S : Finset Site,
      Dominated C ν.toMeasure i j k S := by
  classical
  obtain ⟨C, hC, hb⟩ := hs
  refine ⟨C, hC, fun i j k hij hik hjk S f hf B t ht a ha => ?_⟩
  exact contact_of_near (state_near h) ((eventually_injOn_dyadic B).mono fun n hn =>
    (torus_pull β (dyadicProjection n)).contact
      (hb _ _ _ _ _ (fun _ => h.pos.le) i j k hij hik hjk _) hf hn ht ha)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
