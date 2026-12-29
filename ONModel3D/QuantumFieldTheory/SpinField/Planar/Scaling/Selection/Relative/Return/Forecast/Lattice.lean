module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! Insert the moment estimates and avoidance bound at the two
reported sites on the same finite free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset Filter UniqueCFT.Entropy
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos boxSum_pos axial boxDensity)
open Equator.Window Equator.Window.Ramp
open Equator.Window.Bridge (Layout panel panel_price panel_sq panel_nonneg miss)
open Equator.Window.Prediction (magnetic magnetic_pos magnetic_sq)
open Thermal.Infrared.Panel.White.Bridge.Limit (empty)

variable {Λ J P Q U : Finset Site} {L R : Panel} {M d β : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {f g : Ramp.Channel.Field → ℝ}

open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)

private theorem outside {Λ U S : Finset Site} (hs : S ⊆ Λ)
    (hl : DependsOn f (S : Set Site)) (h : ∀ z ∈ S, z ∉ U) :
    DependsOn (localize Λ f) {z : ↥Λ | z.val ∉ U} := by
  intro σ τ he
  refine hl fun z hz => ?_
  have hm := hs hz
  have hx : σ ⟨z,hm⟩ = τ ⟨z,hm⟩ := he _ (h z hz)
  simp only [fillRegion,dite_eq_left hm]
  exact hx

theorem lattice (hν : IsFreeBoundaryState betaChi ν) (hβ : β ∈ Set.Ioo (0:ℝ) 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℕ, ∀ {Λ U J P Q : Finset Site} {L R : Panel} {M d : ℝ},
      ResamplesWindow betaChi U (volumeLaw betaChi Λ 0 XY.aligned) → U ⊆ Λ →
      J ⊆ U → P ⊆ U \ (J ∪ Q) → Q ⊆ U \ (J ∪ L.support) →
      L.support ⊆ U → R.support ⊆ U →
      1 ≤ M → L.Fits L.support M → R.Fits R.support M →
      (∀ x ∈ L.support, move x (box (s+1)) ⊆ Λ) →
      (∀ y ∈ R.support, move y (box (s+1)) ⊆ Λ) →
      (∀ x ∈ L.support, ∀ y ∈ R.support, (s:ℝ)+1+s < dist x y) →
      (∀ x ∈ L.support, ∀ z ∈ J ∪ P, z ∉ move x (box s)) →
      (∀ y ∈ R.support, ∀ z ∈ J ∪ Q, z ∉ move y (box s)) →
      0 < d →
      (let H := White.H (volumeLaw betaChi Λ 0 XY.aligned) (boxSum ν s)
       2*cmi H (truth Q) (truth J ∪ L.read) (truth P) ≤ d^2 ∧
       2*cmi H (truth L.support) (truth J ∪ R.read) (truth Q) ≤ d^2) →
      ∀ f g : Ramp.Channel.Field → ℝ,
        Continuous f → (∀ x, |f x| ≤ 1) →
        DependsOn f ((J ∪ P : Finset Site) : Set Site) →
        Continuous g → (∀ x, |g x| ≤ 1) →
        DependsOn g ((J ∪ Q : Finset Site) : Set Site) →
        bare Λ J (boxSum ν s) f g ≤ 3*d +
          4*(M/boxSum ν s)^2 * factor ν K M β s * missedTotal ν J Λ β L R := by
  obtain ⟨K,hK,ht⟩ := Root.Charge.triple_bound hν Current.bounded_twist hβ.1 hβ.2
  refine ⟨K,hK,?_⟩
  intro s Λ U J P Q L R M d hres hu hj hp hq hl hr hM hl' hr' hx hy hxy
    hx' hy' hd hc f g hf hF hf' hg hG hg'
  let X := boxSum ν s
  let D := panel empty X (empty_subset Λ)
  let A := panel L X (hl.trans hu)
  let B := panel R X (hr.trans hu)
  let E := 4*M
  have hX := boxSum_pos hν s
  have hm := zero_le_one.trans hM
  have hz (z : ↥Λ) : D.price z = 0 := by
    exact Finset.sum_eq_zero fun i _ => (notMem_empty _ i.1.property).elim
  have hprice (z : ↥Λ) : ((D.join A).join B).price z ≤ E/X := by
    rw [Bridge.Channel.price_join,Bridge.Channel.price_join,hz,zero_add]
    exact (add_le_add (panel_price L X (hl.trans hu) hX hm hl' z)
      (panel_price R X (hr.trans hu) hX hm hr' z)).trans_eq (by unfold E; ring)
  have hP := (union_subset hj (hp.trans sdiff_subset)).trans hu
  have hQ := (union_subset hj (hq.trans sdiff_subset)).trans hu
  have h₀ := ht s (J := J) (E := E) D A B (localize Λ f) (localize Λ g)
    (fun i => hx _ i.1.property) (fun j => hy _ j.1.property)
    (fun i j => hxy _ i.1.property _ j.1.property)
    (fun z hz i => hx' _ i.1.property z (mem_union_left _ hz))
    (fun z hz j => hy' _ j.1.property z (mem_union_left _ hz))
    (localize_cont Λ hf) (localize_cont Λ hg) (fun _ => hF _) (fun _ => hG _)
    (fun i => outside hP hf' (hx' _ i.1.property)) (fun j => outside hQ hg' (hy' _ j.1.property))
    (panel_nonneg _ _ _) (panel_nonneg _ _ _) (panel_nonneg _ _ _) hprice
  exact (bound XY.aligned hres hu hj hp hq hl hr hf hF hf' hg hG hg' hd hc.1 hc.2 h₀).trans
    (add_le_add le_rfl (site_cost hν (hl.trans hu) (hr.trans hu) hm hl' hr'
      (factor_nonneg hν hK M β s) β J s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
