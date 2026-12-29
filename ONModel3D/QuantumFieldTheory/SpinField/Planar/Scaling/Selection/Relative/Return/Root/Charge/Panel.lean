module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Charge.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Limit

import Mathlib.Tactic.Ring

/-! The two actual panels pay their physical prices, with no initial
noisy report, while each opposite reading stays outside its root cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root.Charge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Equator.Arm.Opening.Guard
open Equator.Window.Bridge (Channel panel panel_nonneg panel_price miss)
open Equator.Window.Ramp (Panel)

local notation "zeroPanel" => Thermal.Infrared.Panel.White.Bridge.Limit.empty
open Thermal.Infrared.Panel.White.Bridge.Limit (empty_subset)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem panel_pair (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℕ) {Λ J : Finset Site} {P Q : Panel} {M N X E : ℝ}
      (hP : P.support ⊆ Λ) (hQ : Q.support ⊆ Λ),
      0 < X → 0 ≤ M → 0 ≤ N → P.Fits P.support M → Q.Fits Q.support N →
      2*(M+N)/X ≤ E/boxSum ν R →
      (∀ x ∈ P.support, move x (box (R+1)) ⊆ Λ) →
      (∀ y ∈ Q.support, move y (box (R+1)) ⊆ Λ) →
      (∀ x ∈ P.support, ∀ y ∈ Q.support, (R:ℝ)+1+R < dist x y) →
      (∀ z ∈ J, ∀ x ∈ P.support, z ∉ move x (box R)) →
      (∀ z ∈ J, ∀ y ∈ Q.support, z ∉ move y (box R)) →
      (∀ x ∈ P.support, x 0 + (R:ℤ) ≤ 0) →
      (∀ y ∈ Q.support, 0 ≤ y 0 - (R:ℤ)) →
      ∀ (F G : (↥Λ → Spin 2) → ℝ),
      Continuous F → Continuous G → (∀ σ, |F σ| ≤ 1) → (∀ σ, |G σ| ≤ 1) →
      DependsOn F {z : ↥Λ | 0 < z.val 0} → DependsOn G {z : ↥Λ | z.val 0 < 0} →
      let D := panel zeroPanel X (empty_subset Λ)
      let A := panel P X hP
      let B := panel Q X hQ
      let a := K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic ν R
      let b := K * (1+|E|) * Equator.Window.Prediction.magnetic ν R * Equator.Window.Prediction.magnetic ν R
      Flow.tripleBound A B (freeGraph betaChi_pos.le Λ) (observedSites Λ J) D F G
        (fun i j => 4*a*a*b^(1-β) *
          (twoPoint ν (j.1.val-i.1.val) * miss ν J i.1.val j.1.val Λ)^β) := by
  obtain ⟨K,hK,hh⟩ := triple_bound hν ht hβ hβ'
  refine ⟨K,hK,?_⟩
  intro R Λ J P Q M N X E hP hQ hX hM hN hPM hQN hbudget hx hy hd hJx hJy hleft hright F G hf hg hF hG hFo hGo
  let D := panel zeroPanel X (empty_subset Λ)
  let A := panel P X hP
  let B := panel Q X hQ
  have hd₀ (z : ↥Λ) : D.price z = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (Finset.notMem_empty _ i.1.property).elim
  have hprice (z : ↥Λ) : ((D.join A).join B).price z ≤ E/boxSum ν R := by
    rw [Channel.price_join,Channel.price_join,hd₀,zero_add]
    exact ((add_le_add (panel_price P X hP hX hM hPM z)
      (panel_price Q X hQ hX hN hQN z)).trans_eq (by ring)).trans hbudget
  have hF' (i : ↥P.support × Fin 2) : DependsOn F {z : ↥Λ | z.val ∉ move (A.atSite i).val (box R)} := by
    apply hFo.mono
    intro z hz hm
    have hb := (box_mem_iff _ _).mp (Hole.mem_cube.mp hm) 0
    change 0 < z.val 0 at hz
    change -(R:ℤ) ≤ z.val 0-i.1.val 0 ∧ z.val 0-i.1.val 0 ≤ (R:ℤ) at hb
    exact (show False by have hl := hleft i.1.val i.1.property; omega)
  have hG' (j : ↥Q.support × Fin 2) : DependsOn G {z : ↥Λ | z.val ∉ move (B.atSite j).val (box R)} := by
    apply hGo.mono
    intro z hz hm
    have hb := (box_mem_iff _ _).mp (Hole.mem_cube.mp hm) 0
    change z.val 0 < 0 at hz
    change -(R:ℤ) ≤ z.val 0-j.1.val 0 ∧ z.val 0-j.1.val 0 ≤ (R:ℤ) at hb
    exact (show False by have hr := hright j.1.val j.1.property; omega)
  exact hh R D A B F G (fun i => hx _ i.1.property) (fun j => hy _ j.1.property)
    (fun i j => hd _ i.1.property _ j.1.property)
    (fun z hz i => hJx z hz _ i.1.property) (fun z hz j => hJy z hz _ j.1.property)
    hf hg hF hG hF' hG' (panel_nonneg _ _ _) (panel_nonneg _ _ _) (panel_nonneg _ _ _) hprice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root.Charge
end
