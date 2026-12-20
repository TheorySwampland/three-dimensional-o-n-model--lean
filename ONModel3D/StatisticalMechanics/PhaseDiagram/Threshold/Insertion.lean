module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Star
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrate the spin at the origin before the remaining coordinates,
continuity/star.md, lines 15–22. The product splitting follows
LayerBridge.Capacity.Conditional. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

theorem spin_insert {T : Type} [Fintype T] [DecidableEq T]
    (x : T) {F : (T → Spin N) → ℝ} (hf : Continuous F) :
    (∫ η, F η ∂spinProduct N T) =
      ∫ η, ∫ s, F (Function.update η x s) ∂sphereLaw N ∂spinProduct N T := by
  let e := Homeomorph.piSplitAt x (fun _ => Spin N)
  let ρ := spinProduct N {i : T // i ≠ x}
  have hp : MeasurePreserving e.toMeasurableEquiv (spinProduct N T) ((sphereLaw N).prod ρ) := by
    have h₀ := measurePreserving_piEquivPiSubtypeProd (fun _ : T => sphereLaw N) (fun i => i = x)
    let _ : Fintype {i : T // i = x} := Subtype.fintype (fun i => i = x)
    have h₁ := measurePreserving_piUnique (fun _ : {i : T // i = x} => sphereLaw N)
    exact (h₁.prod (MeasurePreserving.id _)).comp h₀
  have hs : MeasurePreserving (fun η => (e η).2) (spinProduct N T) ρ :=
    measurePreserving_snd.comp hp
  have hi : Integrable (fun p => F (e.symm p)) ((sphereLaw N).prod ρ) :=
    (hf.comp e.symm.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (η : T → Spin N) (s : Spin N) :
      e.symm (s, (e η).2) = Function.update η x s := by
    have h := e.apply_symm_apply (s, (e η).2)
    funext i
    by_cases hix : i = x
    · subst i
      rw [Function.update_self]
      exact congrArg Prod.fst h
    · rw [Function.update_of_ne hix]
      exact congrArg (fun p => p.2 ⟨i,hix⟩) h
  refine ((hp.symm _).integral_comp' F).symm.trans ((integral_prod_symm _ hi).trans ?_)
  rw [← hs.map_eq, integral_map hs.measurable.aemeasurable
    (hi.integral_prod_right.aestronglyMeasurable.mono_ac hs.map_eq.absolutelyContinuous)]
  simp only [he]

theorem origin_integral (L : Side) (β : ℝ) {F : PeriodicConfig N (Cube L) → ℝ}
    (hf : Continuous F) :
    (∫ η, F η * torusWeight β (project L) η ∂spinProduct N (Cube L)) =
      ∫ η, Real.exp (rest L β η) *
        (∫ s : Spin N, F (Function.update η 0 s) * Real.exp ⟪s.val, field L β η⟫_ℝ ∂sphereLaw N)
        ∂spinProduct N (Cube L) := by
  rw [spin_insert 0 (hf.fun_mul (continuous_torusWeight N β (project L)))]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [torusWeight, energy_eq, rest_update, field_update, Function.update_self, Real.exp_add,
    mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
