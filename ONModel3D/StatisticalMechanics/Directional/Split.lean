module

public import ONModel3D.StatisticalMechanics.SingleSite
import Mathlib.MeasureTheory.Integral.Prod

/-! Split the independent spin prior when deleting one site in
ising-ii/random.md, lines 95–112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {N : ℕ+} {U V : Finset Site} {x : Site}

def prior (U : Finset Site) (σ : SpinConfiguration N) (F : SpinConfiguration N → ℝ) : ℝ :=
  ∫ η, F (fillRegion U σ η) ∂reference N U

theorem prior_union (h : Disjoint U V) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    prior (U ∪ V) σ F = prior U σ (fun τ => prior V τ F) := by
  let e := MeasurableEquiv.piFinsetUnion (fun _ => Spin N) h
  have hp : MeasurePreserving e ((reference N U).prod (reference N V)) (reference N (U ∪ V)) :=
    measurePreserving_piFinsetUnion h (fun _ => sphereLaw N)
  let G (η : Pattern N (U ∪ V)) := F (fillRegion (U ∪ V) σ η)
  have hi : Integrable G (reference N (U ∪ V)) :=
    (hf.comp (continuous_fill _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (hp.integral_comp' G).symm.trans ((integral_prod (G ∘ e)
    (hp.integrable_comp_of_integrable hi)).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun ξ => integral_congr_ae (ae_of_all _ fun η => ?_))
  change F (fillRegion (U ∪ V) σ (e (ξ,η))) = F (fillRegion V (fillRegion U σ ξ) η)
  apply congrArg F
  funext i
  by_cases hv : i ∈ V
  · have hi' := Finset.mem_union_right U hv
    rw [fillRegion, dite_eq_left hi', fillRegion, dite_eq_left hv]
    exact Equiv.piFinsetUnion_right (fun _ => Spin N) h (f := ξ) (g := η) hv hi'
  by_cases hu : i ∈ U
  · have hi' := Finset.mem_union_left V hu
    rw [fillRegion, dite_eq_left hi', fillRegion, dite_eq_right hv, fillRegion, dite_eq_left hu]
    exact Equiv.piFinsetUnion_left (fun _ => Spin N) h (f := ξ) (g := η) hu hi'
  · simp [fillRegion, hu, hv]

theorem prior_singleton (x : Site) (σ : SpinConfiguration N) (F : SpinConfiguration N → ℝ) :
    prior {x} σ F = ∫ s, F (Function.update σ x s) ∂sphereLaw N := by
  rw [prior, integral_reference_singleton]
  simp only [fill_singleton]

theorem prior_split (hx : x ∈ U) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    prior U σ F = ∫ s, prior (U.erase x) (Function.update σ x s) F ∂sphereLaw N := by
  have h : Disjoint {x} (U.erase x) := by simp
  have he := prior_union h σ hf
  rwa [Finset.singleton_union, Finset.insert_erase hx, prior_singleton] at he

theorem prior_split_rev (hx : x ∈ U) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
    prior U σ F = prior (U.erase x) σ (fun τ => ∫ s, F (Function.update τ x s) ∂sphereLaw N) := by
  have h : Disjoint (U.erase x) {x} := by simp
  have he := prior_union h σ hf
  simpa only [Finset.union_comm (U.erase x) {x}, Finset.singleton_union,
    Finset.insert_erase hx, prior_singleton] using he

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
end
