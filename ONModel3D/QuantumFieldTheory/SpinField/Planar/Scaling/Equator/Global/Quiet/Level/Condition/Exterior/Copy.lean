module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Exterior.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Exterior.Project

/-! On the whole graph the spin profile differs from a reference
window by an exterior multiplier. It persists unchanged when only
the outer spins, a subset of inner spins and a white panel are read. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory Finset StatisticalMechanics
open Equator.Window.Ramp
open White (labels Tag Sample)
open Equator.Window.Ramp.Budget.Centered (odds reading whole logDensity)
open LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction

variable {K : Type} [Fintype K] {Λ U I J : Finset Site}
    {ν : Channel.State} {D : Finset Tag}

private theorem overlap (hi : I ⊆ U) (hu : U ⊆ Λ) (hj : J ⊆ I) (D : Finset Tag) :
    labels (J ∪ Λ \ I) D ∩ labels U D = labels (J ∪ U \ I) D := by
  ext x
  cases x with
  | inl x =>
    simp only [labels,truth,mem_inter,mem_union,mem_image,Sum.inl.injEq,exists_eq_right,
      reduceCtorEq,and_false,exists_false,or_false,mem_sdiff]
    constructor
    · rintro ⟨h,hU⟩
      exact h.imp_right (fun t => ⟨hU,t.2⟩)
    · rintro (hx|⟨hx,hn⟩)
      · exact ⟨.inl hx,hi (hj hx)⟩
      · exact ⟨.inr ⟨hu hx,hn⟩,hx⟩
  | inr x => simp [labels,truth]

theorem copy (g : NonGaussian.Bridge.Graph ↥Λ K) (σ : Channel.Field)
    (hν : ResamplesWindow betaChi U ν) (hi : I ⊆ U) (hu : U ⊆ Λ)
    (hd : DependsOn (fun τ => (profile g).f τ / Budget.actual ν U τ) (↑(Λ \ I) : Set Site)) :
    Nonempty (Exterior (graphLaw g σ) ν U I (U \ I) (Λ \ I)) := by
  let v := fun τ => Real.log ((profile g).f τ / Budget.actual ν U τ)
  have hc : Continuous v := ((profile g).continuous.div (Budget.continuous_actual ν U)
    (fun τ => (Budget.positive ν U τ).ne')).log (fun τ =>
      (div_pos ((profile g).pos τ) (Budget.positive ν U τ)).ne')
  refine ⟨⟨v,hc,hν,hi,?_⟩⟩
  intro X J D hj hD
  have hs (j) (hj : j ∈ D) := hi (hD j hj)
  have h₁ := reading X hν (Subset.refl _) hs
  have h₂ := reading (J := J ∪ U \ I) X hν (union_subset (hj.trans hi) sdiff_subset) hs
  have hv : Integrable (fun p : Sample => v p.1) (White.law (graphLaw g σ) X) :=
    (White.spin_law X (graphLaw g σ)).integrable_comp_of_integrable
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  refine project (v := fun p => v p.1) h₁ h₂ (overlap hi hu hj D) (hc.measurable.comp measurable_fst)
    (White.on_iff.mp fun _ _ he _ => congrArg Real.log
      (hd fun i h => he _ (mem_union_right _ h))) hv
    (log_integrable _ _ _ _ _ _) ?_
  intro t ht ht'
  have hF : (graphLaw g σ).toMeasure.map (read Λ) =
      (reference 2 Λ).withDensity (fun η => ENNReal.ofReal (density g 1 η / vacuum g 1)) :=
    (graph_pattern g σ).map_eq
  have hJ : J ∪ Λ \ I ⊆ Λ := union_subset (hj.trans (hi.trans hu)) sdiff_subset
  have honn : White.On Λ D t := fun x y hx hy => ht'.on x y (fun i hm => hx i (hJ hm)) hy
  rw [full_lintegral ((density_one g).div_const (vacuum g 1)).measurable
    (fun η => div_pos (density_pos g 1 η) (vacuum_pos g 1)) hF X (fun j hm => hu (hs j hm)) ht honn]
  refine lintegral_congr fun p => congrArg (t p * ·) ?_
  change ENNReal.ofReal ((profile g).f p.1 * Real.exp _) =
    ENNReal.ofReal (Real.exp (v p.1 + logDensity ν X U U D p))
  rw [whole,← add_assoc,Real.exp_add]
  unfold v
  rw [Real.exp_add,Real.exp_log (div_pos ((profile g).pos _) (Budget.positive ..)),
    Real.exp_log (Budget.positive ..),div_mul_cancel₀ _ (Budget.positive ..).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
