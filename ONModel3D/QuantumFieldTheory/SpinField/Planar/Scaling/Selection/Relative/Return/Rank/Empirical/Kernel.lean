module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Empirical
import Mathlib.MeasureTheory.Measure.Prod

/-! A pinned separator identifies the actual outer-wall density
relative to the conditional marginals with the two-step bridge. -/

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

variable {β : ℝ} {Ω S Z U V W : Finset Site}

private theorem realMass (A : Finset Site) : (reference 2 A).IsOpenPosMeasure :=
  Measure.pi.isOpenPosMeasure (fun _ : ↥A => sphereLaw 2)

private theorem pair_tests {f g : Pattern 2 U × Pattern 2 W → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (F : C(Pattern 2 U,ℝ)) (G : C(Pattern 2 W,ℝ)),
      (∫ x, (F x.1*G x.2)*f x ∂(reference 2 U).prod (reference 2 W)) =
        ∫ x, (F x.1*G x.2)*g x ∂(reference 2 U).prod (reference 2 W)) :
    f = g := by
  have := realMass U
  have := realMass W
  funext x
  refine congrFun (eq_of_density_tests (reference 2 W)
    (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) ?_) x.2
  intro G
  have hf' := (G.continuous.comp continuous_snd).mul hf
  have hg' := (G.continuous.comp continuous_snd).mul hg
  refine congrFun (eq_of_density_tests (reference 2 U)
    (continuous_mean hf') (continuous_mean hg') ?_) x.1
  intro F
  have hFc : Continuous (fun x : Pattern 2 U × Pattern 2 W => F x.1) :=
    F.continuous.comp continuous_fst
  have hGc : Continuous (fun x : Pattern 2 U × Pattern 2 W => G x.2) :=
    G.continuous.comp continuous_snd
  let m := (reference 2 U).prod (reference 2 W)
  have hi : Integrable (fun x => (F x.1*G x.2)*f x) m :=
    compact_integrable ((hFc.mul hGc).mul hf)
  have hj : Integrable (fun x => (F x.1*G x.2)*g x) m :=
    compact_integrable ((hFc.mul hGc).mul hg)
  have ht := (integral_prod _ hi).symm.trans ((he F G).trans (integral_prod _ hj))
  simpa only [mul_assoc,integral_const_mul,Pi.mul_apply,Function.comp_apply] using ht

private theorem triple_pair (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hν : InRegion β S ν) (hZ : Z ⊆ S) (hU : U ⊆ S) (hW : W ⊆ S)
    (hZW : Disjoint Z W) (hWU : Disjoint (Z ∪ W) U)
    (hUW : Disjoint U W) (hZUW : Disjoint Z (U ∪ W)) (x : Pattern 2 Z × Pattern 2 U × Pattern 2 W) :
    tripleDensity ν β hZW hWU x = pairDensity ν β hZUW (x.1,join hUW x.2) := by
  let J := (MeasurableEquiv.refl (Pattern 2 Z)).prodCongr (join (N := 2) hUW)
  have hJ : MeasurePreserving J ((reference 2 Z).prod ((reference 2 U).prod (reference 2 W)))
      ((reference 2 Z).prod (reference 2 (U ∪ W))) :=
    (MeasurePreserving.id _).prod (joinSpins_preserving 2 (Equiv.Finset.union U W hUW))
  have := realMass Z
  have := realMass U
  have := realMass W
  have : ((reference 2 U).prod (reference 2 W)).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure
  have : ((reference 2 Z).prod ((reference 2 U).prod (reference 2 W))).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure
  have hc : Continuous (fun x : Pattern 2 Z × Pattern 2 U × Pattern 2 W =>
      pairDensity ν β hZUW (x.1,join hUW x.2)) :=
    (pairDensity ν β hZUW).continuous.comp (continuous_fst.prodMk
      ((continuous_join hUW).comp continuous_snd))
  refine congrFun (eq_of_density_tests ((reference 2 Z).prod ((reference 2 U).prod (reference 2 W)))
    (tripleDensity ν β hZW hWU).continuous hc ?_) x
  intro F
  let G := F ∘ J.symm
  have hG : Measurable G := F.continuous.measurable.comp J.symm.measurable
  rw [← triple_integral ν hν hZ hU hW hZW hWU F.continuous.measurable]
  calc
    _ = ∫ σ, G (read Z σ,read (U ∪ W) σ) ∂ν.toMeasure := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      have hJσ : J (read Z σ,read U σ,read W σ) = (read Z σ,read (U ∪ W) σ) :=
        congrArg (fun x => (read Z σ,x)) (join_read hUW σ)
      change F (read Z σ,read U σ,read W σ) = F (J.symm (read Z σ,read (U ∪ W) σ))
      rw [← hJσ,J.symm_apply_apply]
    _ = _ := by
      rw [pair_integral ν hν hZ (union_subset hU hW) hZUW hG]
      refine (hJ.integral_comp' (fun y => G y*pairDensity ν β hZUW y)).symm.trans ?_
      refine integral_congr_ae (.of_forall fun x => ?_)
      change F (J.symm (J x))*pairDensity ν β hZUW (J x) = _
      rw [J.symm_apply_apply]
      rfl

private theorem merge_density (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hν : InRegion β S ν) (hZ : Z ⊆ S) (hU : U ⊆ S) (hV : V ⊆ S)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hVU : Disjoint (Z ∪ V) U)
    (hUV : Disjoint U V) (hZUV : Disjoint Z (U ∪ V))
    (x : Pattern 2 Z × Pattern 2 U × Pattern 2 V) :
    conditionalDensity ν β hZU (x.1,x.2.1) *
        (conditionalDensity ν β hZV (x.1,x.2.2) * cornerRatio ν β hZU hZV hVU x) =
      conditionalDensity ν β hZUV (x.1,join hUV x.2) := by
  have h := weight_mul_ratio ν (β := β) hZU hZV hVU x
  rw [triple_pair ν hν hZ hU hV hZV hVU hUV hZUV] at h
  have hp := (windowDensity_pos β ν x.1).ne'
  change _ = pairDensity ν β hZUV (x.1,join hUV x.2) / windowDensity 2 Z (β,ν) x.1
  apply (eq_div_iff hp).mpr
  rw [← h,weight]
  ring

private theorem step_density (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hVU : Disjoint (Z ∪ V) U)
    (z : Pattern 2 Z) (u : Pattern 2 U) (v : Pattern 2 V) :
    conditionalDensity ν β hVU (join hZV (z,v),u) =
      conditionalDensity ν β hZU (z,u)*cornerRatio ν β hZU hZV hVU (z,u,v) :=
  (conditional_mul_ratio ν hZU hZV hVU (z,u,v)).symm

theorem free_bridge (hβ : 0 ≤ β) (hZ : Z ⊆ Ω) (hV : V ⊆ Ω) (hU : U ⊆ Ω) (hW : W ⊆ Ω)
    (hν : InRegion β S (XY.freeLaw β Ω)) (hZS : Z ⊆ S) (hVS : V ⊆ S) (hUS : U ⊆ S) (hWS : W ⊆ S)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hZW : Disjoint Z W)
    (hVU : Disjoint (Z ∪ V) U) (hVW : Disjoint (Z ∪ V) W) (hWU : Disjoint (Z ∪ W) U)
    {I : Finset ↥Ω} (hs : Split (freeGraph hβ Ω) (observedSites Ω (Z ∪ V)) I)
    (hleft : ∀ i : ↥U, (⟨i.val,hU i.property⟩ : ↥Ω) ∈ I)
    (hright : ∀ i : ↥W, (⟨i.val,hW i.property⟩ : ↥Ω) ∉ I)
    (z : Pattern 2 Z) (u : Pattern 2 U) (w : Pattern 2 W) :
    cornerRatio (XY.freeLaw β Ω) β hZU hZW hWU (z,u,w) =
      mean (reference 2 V) (conditionalDensity (XY.freeLaw β Ω) β hZV)
        (combined (cornerRatio (XY.freeLaw β Ω) β hZU hZV hVU)
          (cornerRatio (XY.freeLaw β Ω) β hZW hZV hVW)) z (u,w) := by
  let ν := XY.freeLaw β Ω
  have hUW : Disjoint U W := ((disjoint_union_left.mp hWU).2).symm
  have hZUW : Disjoint Z (U ∪ W) := disjoint_union_right.mpr ⟨hZU,hZW⟩
  let L (x : Pattern 2 U × Pattern 2 W) := conditionalDensity ν β hZUW (z,join hUW x)
  let Q := conditionalDensity ν β hZV
  let P (x : Pattern 2 U × Pattern 2 V) := conditionalDensity ν β hVU (join hZV (z,x.2),x.1)
  let R (x : Pattern 2 W × Pattern 2 V) := conditionalDensity ν β hVW (join hZV (z,x.2),x.1)
  let M (x : Pattern 2 U × Pattern 2 W) := bridge (reference 2 V) (fun v => Q (z,v)) P R x
  have hL : Continuous L :=
    (conditionalDensity ν β hZUW).continuous.comp (continuous_const.prodMk (continuous_join hUW))
  have hQ : Continuous (fun v => Q (z,v)) :=
    Q.continuous.comp (continuous_const.prodMk continuous_id)
  have hP : Continuous P := (conditionalDensity ν β hVU).continuous.comp
    (((continuous_join hZV).comp (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)
  have hR : Continuous R := (conditionalDensity ν β hVW).continuous.comp
    (((continuous_join hZV).comp (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)
  have he : L = M := by
    apply pair_tests hL (continuous_bridge (reference 2 V) hQ hP hR)
    intro F G
    let U₁ : U ⊆ U ∪ W := subset_union_left
    let W₁ : W ⊆ U ∪ W := subset_union_right
    let H (x : Pattern 2 (U ∪ W)) := F (subRead U₁ x)*G (subRead W₁ x)
    have hH : Continuous H := (F.continuous.comp (continuous_subRead U₁)).mul
      (G.continuous.comp (continuous_subRead W₁))
    have hT := pinned_tower hβ hZ hV (union_subset hU hW) hν hZS hVS hZV hH z
    rw [pinned_density hβ hZ (union_subset hU hW) hν hZS (union_subset hUS hWS) hZUW hH] at hT
    have hC (v : Pattern 2 V) :
        pinned hβ Ω (H ∘ subRead (union_subset hU hW)) (join hZV (z,v)) =
        (∫ u, F u*P (u,v) ∂reference 2 U) * (∫ w, G w*R (w,v) ∂reference 2 W) := by
      change pinned hβ Ω (fun ξ => F (subRead hU ξ)*G (subRead hW ξ)) (join hZV (z,v)) = _
      rw [pinned_factor hβ hU hW hs hleft hright F.continuous G.continuous,
        pinned_density hβ (union_subset hZ hV) hU hν (union_subset hZS hVS) hUS hVU F.continuous,
        pinned_density hβ (union_subset hZ hV) hW hν (union_subset hZS hVS) hWS hVW G.continuous]
    simp_rw [hC] at hT
    rw [← integrate_bridge (reference 2 U) (reference 2 V) (reference 2 W)
      F.continuous hQ G.continuous hP hR] at hT
    refine Eq.trans ?_ hT
    have hj := joinSpins_preserving 2 (Equiv.Finset.union U W hUW)
    refine Eq.trans ?_ (hj.integral_comp'
      (fun x => H x*conditionalDensity ν β hZUW (z,x)))
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hFj : subRead U₁ (join hUW x) = x.1 := by
      funext i
      exact joinSpins_left (Equiv.Finset.union U W hUW) x.1 x.2 i
    have hGj : subRead W₁ (join hUW x) = x.2 := by
      funext i
      exact joinSpins_right (Equiv.Finset.union U W hUW) x.1 x.2 i
    change (F x.1*G x.2)*L x = H (join hUW x)*conditionalDensity ν β hZUW (z,join hUW x)
    rw [show H (join hUW x) = F x.1*G x.2 by simp only [H,hFj,hGj]]
  have hh := congrFun he (u,w)
  change conditionalDensity ν β hZUW (z,join hUW (u,w)) =
    ∫ v, Q (z,v)*(P (u,v)*R (w,v)) ∂reference 2 V at hh
  rw [← merge_density ν hν hZS hUS hWS hZU hZW hWU hUW hZUW (z,u,w)] at hh
  have hPr (v : Pattern 2 V) : P (u,v) = _ := step_density ν hZU hZV hVU z u v
  have hRr (v : Pattern 2 V) : R (w,v) = _ := step_density ν hZW hZV hVW z w v
  simp_rw [hPr,hRr] at hh
  have hf (v : Pattern 2 V) : Q (z,v) *
      ((conditionalDensity ν β hZU (z,u)*cornerRatio ν β hZU hZV hVU (z,u,v)) *
        (conditionalDensity ν β hZW (z,w)*cornerRatio ν β hZW hZV hVW (z,w,v))) =
      (conditionalDensity ν β hZU (z,u)*conditionalDensity ν β hZW (z,w)) *
        (Q (z,v)*(cornerRatio ν β hZU hZV hVU (z,u,v)*cornerRatio ν β hZW hZV hVW (z,w,v))) := by
    ring
  simp_rw [hf,integral_const_mul] at hh
  rw [← mul_assoc] at hh
  change cornerRatio ν β hZU hZW hWU (z,u,w) =
    ∫ v, Q (z,v)*(cornerRatio ν β hZU hZV hVU (z,u,v)*cornerRatio ν β hZW hZV hVW (z,w,v))
      ∂reference 2 V
  exact mul_left_cancel₀ (mul_pos (conditional_positive ν (β := β) hZU (z,u))
    (conditional_positive ν (β := β) hZW (z,w))).ne' hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
