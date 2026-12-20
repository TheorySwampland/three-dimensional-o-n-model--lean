module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.LocalDisc

/-! Integrating out all sites except one gives a continuous test on
that site. It is independent of the measure used at that site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set

variable {V X : Type} [Fintype V] [DecidableEq V] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : V → Measure X) [∀ t, IsFiniteMeasure (μ t)]
    (t : V) {F : (V → X) → ℝ}

theorem split_preserving :
    MeasurePreserving (Homeomorph.piSplitAt t (fun _ => X)).toMeasurableEquiv
      (Measure.pi μ) ((μ t).prod (Measure.pi fun s : {s : V // s ≠ t} => μ s.val)) := by
  have hp := measurePreserving_piEquivPiSubtypeProd μ (fun s => s = t)
  let _ : Fintype {s : V // s = t} := Subtype.fintype (fun s => s = t)
  have hq := measurePreserving_piUnique (fun s : {s : V // s = t} => μ s.val)
  exact (hq.prod (MeasurePreserving.id _)).comp hp

def marginal (F : (V → X) → ℝ) (u : X) : ℝ :=
  ∫ x, F ((Homeomorph.piSplitAt t (fun _ => X)).symm (u,x))
    ∂Measure.pi (fun s : {s : V // s ≠ t} => μ s.val)

theorem marginal_continuous (hF : Continuous F) : Continuous (marginal μ t F) := by
  unfold marginal
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun s : {s : V // s ≠ t} => μ s.val)
    (f := fun u x => F ((Homeomorph.piSplitAt t (fun _ => X)).symm (u,x)))
    (hF.comp (Homeomorph.piSplitAt t (fun _ => X)).symm.continuous) isCompact_univ

theorem integral_marginal (hF : Continuous F) :
    (∫ x, F x ∂Measure.pi μ) = ∫ u, marginal μ t F u ∂μ t := by
  have hp := (split_preserving μ t).symm _
  refine (hp.integral_comp' F).symm.trans ?_
  exact integral_prod _ ((hF.comp (Homeomorph.piSplitAt t (fun _ => X)).symm.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))

omit [∀ t, IsFiniteMeasure (μ t)] [CompactSpace X] [BorelSpace X] in
theorem marginal_update (ν : Measure X) (F : (V → X) → ℝ) :
    marginal (Function.update μ t ν) t F = marginal μ t F := by
  have he : (fun s : {s : V // s ≠ t} => Function.update μ t ν s.val) =
      (fun s : {s : V // s ≠ t} => μ s.val) :=
    funext fun s => Function.update_of_ne s.property _ _
  unfold marginal
  rw [he]

omit [Fintype V] [MetricSpace X] [CompactSpace X] [BorelSpace X] in
theorem update_finite (ν : Measure X) [IsFiniteMeasure ν] :
    ∀ s, IsFiniteMeasure (Function.update μ t ν s) := by
  intro s
  by_cases hs : s = t
  · subst s
    rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne hs]
    infer_instance

theorem integral_update (ν : Measure X) [IsFiniteMeasure ν] (hF : Continuous F) :
    (∫ x, F x ∂Measure.pi (Function.update μ t ν)) = ∫ u, marginal μ t F u ∂ν := by
  let _ := update_finite μ t ν
  rw [integral_marginal _ t hF,marginal_update,Function.update_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
