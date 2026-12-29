module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Empirical

/-! Pinning the free graph gives the conditional density from
the finite-volume law for all continuous true-spin tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory Finset
open StatisticalMechanics.LayerBridge.Capacity
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.LayerChain (eq_of_density_tests)
open Recovery.Block.Compact (continuous_mean compact_integrable)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (free_integral mean_cont mean_congr mean_projection
  observedSites mem_observedSites)

variable {β : ℝ} {Ω D A B S : Finset Site}

def subRead (h : A ⊆ Ω) (ξ : Pattern 2 Ω) : Pattern 2 A :=
  fun i => ξ ⟨i.val,h i.property⟩

theorem continuous_subRead (h : A ⊆ Ω) : Continuous (subRead h) :=
  continuous_pi fun _ => continuous_apply _

private theorem subRead_fill (h : A ⊆ Ω) (ξ : Pattern 2 Ω) :
    subRead h ξ = read A (fillRegion Ω XY.aligned ξ) := by
  funext i
  change ξ ⟨i.val,h i.property⟩ = fillRegion Ω XY.aligned ξ i.val
  simp [fillRegion,h i.property]

def pinned (hβ : 0 ≤ β) (Ω : Finset Site) (F : Pattern 2 Ω → ℝ) (z : Pattern 2 D) :=
  NonGaussian.Bridge.Prediction.mean (freeGraph hβ Ω) (observedSites Ω D) F
    (read Ω (fillRegion D XY.aligned z))

theorem continuous_pinned (hβ : 0 ≤ β) (D : Finset Site) {F : Pattern 2 Ω → ℝ}
    (hF : Continuous F) : Continuous (pinned (D := D) hβ Ω F) :=
  (mean_cont _ _ hF).comp ((continuous_read Ω).comp (continuous_fill D XY.aligned))

private theorem pinned_read (hβ : 0 ≤ β) (hD : D ⊆ Ω) (F : Pattern 2 Ω → ℝ) (ξ : Pattern 2 Ω) :
    pinned hβ Ω F (subRead hD ξ) =
      NonGaussian.Bridge.Prediction.mean (freeGraph hβ Ω) (observedSites Ω D) F ξ := by
  apply mean_congr
  intro i hi
  have hi' := (mem_observedSites Ω D i).mp hi
  change fillRegion D XY.aligned (subRead hD ξ) i.val = ξ i
  simp [fillRegion,hi',subRead]

theorem pinned_projection (hβ : 0 ≤ β) (hD : D ⊆ Ω) (hA : A ⊆ Ω)
    {F : Pattern 2 A → ℝ} {H : Pattern 2 D → ℝ} (hF : Continuous F) (hH : Continuous H) :
    (∫ σ, F (read A σ)*H (read D σ) ∂(XY.freeLaw β Ω).toMeasure) =
      ∫ σ, pinned hβ Ω (F ∘ subRead hA) (read D σ)*H (read D σ) ∂(XY.freeLaw β Ω).toMeasure := by
  have hc : Continuous (fun σ => F (read A σ)*H (read D σ)) :=
    (hF.comp (continuous_read A)).mul (hH.comp (continuous_read D))
  have hp : Continuous (fun σ => pinned hβ Ω (F ∘ subRead hA) (read D σ)*H (read D σ)) :=
    ((continuous_pinned hβ D (hF.comp (continuous_subRead hA))).comp
      (continuous_read D)).mul (hH.comp (continuous_read D))
  rw [free_integral hβ Ω hc,free_integral hβ Ω hp]
  simp_rw [← subRead_fill hA,← subRead_fill hD,pinned_read hβ hD]
  refine congrArg (· / _) (mean_projection (freeGraph hβ Ω) (observedSites Ω D)
    (hF.comp (continuous_subRead hA)) (hH.comp (continuous_subRead hD)) ?_)
  intro η ξ
  apply congrArg H
  funext i
  simp [subRead,splice,mem_observedSites,i.property]

theorem pinned_density (hβ : 0 ≤ β) (hD : D ⊆ Ω) (hA : A ⊆ Ω)
    (hν : InRegion β S (XY.freeLaw β Ω)) (hDS : D ⊆ S) (hAS : A ⊆ S) (h : Disjoint D A)
    {F : Pattern 2 A → ℝ} (hF : Continuous F) (z : Pattern 2 D) :
    pinned hβ Ω (F ∘ subRead hA) z =
      ∫ a, F a * conditionalDensity (XY.freeLaw β Ω) β h (z,a) ∂reference 2 A := by
  let ν := XY.freeLaw β Ω
  let s := windowDensity 2 D (β,ν)
  let p := pinned (D := D) hβ Ω (F ∘ subRead hA)
  let q (z : Pattern 2 D) := ∫ a, F a * conditionalDensity ν β h (z,a) ∂reference 2 A
  have hp := continuous_pinned hβ D (hF.comp (continuous_subRead hA))
  have hq : Continuous q := by
    unfold q
    exact continuous_mean ((hF.comp continuous_snd).mul (conditionalDensity ν β h).continuous)
  have : (reference 2 D).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ↥D => sphereLaw 2)
  have he : (fun z => p z*s z) = fun z => q z*s z := by
    apply eq_of_density_tests (reference 2 D) (hp.mul s.continuous) (hq.mul s.continuous)
    intro H
    have hproj := pinned_projection hβ hD hA hF H.continuous
    have h₁ := integral_window (hν _ hDS).window (hp.measurable.mul H.continuous.measurable)
    change (∫ σ, p (read D σ)*H (read D σ) ∂ν.toMeasure) =
      ∫ z, (p z*H z)*s z ∂reference 2 D at h₁
    rw [h₁] at hproj
    have h₂ := pair_integral ν hν hDS hAS h
      ((hF.measurable.comp measurable_snd).mul (H.continuous.measurable.comp measurable_fst))
    change (∫ σ, F (read A σ)*H (read D σ) ∂ν.toMeasure) =
      ∫ x, (F x.2*H x.1)*pairDensity ν β h x ∂(reference 2 D).prod (reference 2 A) at h₂
    rw [h₂] at hproj
    have hc := ((hF.comp continuous_snd).mul (H.continuous.comp continuous_fst)).mul
      (pairDensity ν β h).continuous
    rw [integral_prod (fun x => (F x.2*H x.1)*pairDensity ν β h x) (compact_integrable hc)] at hproj
    calc
      _ = ∫ z, (p z*H z)*s z ∂reference 2 D :=
        integral_congr_ae (.of_forall fun z => by
          change H z * (p z*s z) = (p z*H z)*s z
          ring)
      _ = ∫ z, ∫ a, (F a*H z)*pairDensity ν β h (z,a) ∂reference 2 A ∂reference 2 D := hproj.symm
      _ = _ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        change (∫ a, (F a*H z)*pairDensity ν β h (z,a) ∂reference 2 A) = H z*(q z*s z)
        unfold q
        rw [← integral_mul_const,← integral_const_mul]
        refine integral_congr_ae (.of_forall fun a => ?_)
        dsimp only [conditionalDensity,ContinuousMap.coe_mk]
        have hs : 0 < s z := windowDensity_pos β ν z
        change F a*H z*pairDensity ν β h (z,a) =
          H z*(F a*(pairDensity ν β h (z,a) / s z)*s z)
        rw [mul_assoc (F a) (pairDensity ν β h (z,a) / s z) (s z),div_mul_cancel₀ _ hs.ne']
        ring
  exact mul_right_cancel₀ (windowDensity_pos β ν z).ne' (congrFun he z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
