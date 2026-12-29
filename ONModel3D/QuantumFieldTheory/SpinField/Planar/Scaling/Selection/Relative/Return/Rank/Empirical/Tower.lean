module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Empirical

/-! The free-graph conditional prediction can be computed by first
pinning the report and bridge wall and then integrating the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory Finset
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read)
open StatisticalMechanics.LayerChain (eq_of_density_tests)
open Recovery.Block.Compact (continuous_mean compact_integrable)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Window.Bridge (Split)

variable {β : ℝ} {Ω A D S Z V U W : Finset Site}

theorem subRead_read (h : A ⊆ Ω) (σ : SpinConfiguration 2) :
    subRead h (read Ω σ) = read A σ := rfl

theorem pinned_tower (hβ : 0 ≤ β) (hZ : Z ⊆ Ω) (hV : V ⊆ Ω) (hA : A ⊆ Ω)
    (hν : InRegion β S (XY.freeLaw β Ω)) (hZS : Z ⊆ S) (hVS : V ⊆ S)
    (h : Disjoint Z V) {F : Pattern 2 A → ℝ} (hF : Continuous F) (z : Pattern 2 Z) :
    pinned hβ Ω (F ∘ subRead hA) z =
      ∫ v, conditionalDensity (XY.freeLaw β Ω) β h (z,v) *
        pinned hβ Ω (F ∘ subRead hA) (join h (z,v)) ∂reference 2 V := by
  let ν := XY.freeLaw β Ω
  let s := windowDensity 2 Z (β,ν)
  let P := pinned (D := Z) hβ Ω (F ∘ subRead hA)
  let R := pinned (D := Z ∪ V) hβ Ω (F ∘ subRead hA)
  let Q (z : Pattern 2 Z) := ∫ v, conditionalDensity ν β h (z,v)*R (join h (z,v)) ∂reference 2 V
  have hP := continuous_pinned hβ Z (hF.comp (continuous_subRead hA))
  have hR := continuous_pinned hβ (Z ∪ V) (hF.comp (continuous_subRead hA))
  have hQ : Continuous Q := continuous_mean ((conditionalDensity ν β h).continuous.mul
    (hR.comp (continuous_join h)))
  have : (reference 2 Z).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥Z => sphereLaw 2)
  have he : (fun z => P z*s z) = fun z => Q z*s z := by
    apply eq_of_density_tests (reference 2 Z) (hP.mul s.continuous) (hQ.mul s.continuous)
    intro H
    let hsub : Z ⊆ Z ∪ V := subset_union_left
    have h₁ := pinned_projection hβ hZ hA hF H.continuous
    have h₂ := pinned_projection hβ (union_subset hZ hV) hA hF
      (H.continuous.comp (continuous_subRead hsub))
    simp only [Function.comp_apply,subRead_read] at h₂
    have hp := h₁.symm.trans h₂
    have hp₁ := integral_window (hν _ hZS).window (hP.measurable.mul H.continuous.measurable)
    change (∫ σ, P (read Z σ)*H (read Z σ) ∂ν.toMeasure) =
      ∫ z, (P z*H z)*s z ∂reference 2 Z at hp₁
    rw [hp₁] at hp
    have hc : Continuous (fun x : Pattern 2 Z × Pattern 2 V => R (join h x)*H x.1) :=
      (hR.comp (continuous_join h)).mul (H.continuous.comp continuous_fst)
    have hp₂ := pair_integral ν hν hZS hVS h hc.measurable
    simp only [join_read] at hp₂
    rw [hp₂,integral_prod (fun x => (R (join h x)*H x.1)*pairDensity ν β h x)
      (compact_integrable (hc.mul (pairDensity ν β h).continuous))] at hp
    calc
      _ = ∫ z, (P z*H z)*s z ∂reference 2 Z :=
        integral_congr_ae (.of_forall fun z => by
          change H z*(P z*s z) = (P z*H z)*s z
          ring)
      _ = ∫ z, ∫ v, (R (join h (z,v))*H z)*pairDensity ν β h (z,v)
          ∂reference 2 V ∂reference 2 Z := hp
      _ = _ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        change (∫ v, (R (join h (z,v))*H z)*pairDensity ν β h (z,v) ∂reference 2 V) =
          H z*(Q z*s z)
        unfold Q
        rw [← integral_mul_const,← integral_const_mul]
        refine integral_congr_ae (.of_forall fun v => ?_)
        have hs : 0 < s z := windowDensity_pos β ν z
        change (R (join h (z,v))*H z)*pairDensity ν β h (z,v) =
          H z*((pairDensity ν β h (z,v) / s z * R (join h (z,v)))*s z)
        rw [mul_right_comm _ _ (s z),div_mul_cancel₀ _ hs.ne']
        ring
  exact mul_right_cancel₀ (windowDensity_pos β ν z).ne' (congrFun he z)

theorem pinned_factor (hβ : 0 ≤ β) (hU : U ⊆ Ω) (hW : W ⊆ Ω)
    {I : Finset ↥Ω} (hs : Split (freeGraph hβ Ω) (observedSites Ω D) I)
    (hleft : ∀ i : ↥U, (⟨i.val,hU i.property⟩ : ↥Ω) ∈ I)
    (hright : ∀ i : ↥W, (⟨i.val,hW i.property⟩ : ↥Ω) ∉ I)
    {F : Pattern 2 U → ℝ} {G : Pattern 2 W → ℝ} (hF : Continuous F) (hG : Continuous G)
    (z : Pattern 2 D) :
    pinned hβ Ω (fun ξ => F (subRead hU ξ)*G (subRead hW ξ)) z =
      pinned hβ Ω (F ∘ subRead hU) z * pinned hβ Ω (G ∘ subRead hW) z :=
  mean_factor hs (hF.comp (continuous_subRead hU)) (hG.comp (continuous_subRead hW))
    (fun _ _ he => congrArg F (funext fun i => he _ (hleft i)))
    (fun _ _ he => congrArg G (funext fun i => he _ (hright i))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
