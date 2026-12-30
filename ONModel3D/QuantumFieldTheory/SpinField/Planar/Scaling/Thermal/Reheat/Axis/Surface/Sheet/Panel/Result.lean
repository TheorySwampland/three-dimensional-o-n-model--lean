module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Offer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Panel.Chain
import Mathlib.Tactic.Linarith

/-! One panel screens all covered separators both in the full thermal
state and eventually in each sufficiently large finite sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen

open MeasureTheory Filter Finset StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum)
open Equator.Window
open Ramp (Panel Label truth sites)
open UniqueCFT.Entropy (cmi)
open Planar.Recovery.Block (Cover.bounded)
open Planar.Recovery.Block.Screen (clip cost region wall Separates)
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open Equator.Prior.Sheet (cube_mono)
open Planar.Recovery.Block.Screen (region_mono)

theorem uniform (ht : Current.BoundedTwist) (hT : Transfer) : Uniform := by
  obtain ⟨M,δ,hM,hδ,h⟩ := hT
  intro m ε hε
  let e := ε / ((m:ℝ)+1) / M
  have he : 0 < e := by positivity
  obtain ⟨L,θ,hL,hθ,hf⟩ := offer ht m e he
  refine ⟨L,min δ θ,hL,lt_min hδ hθ,?_⟩
  filter_upwards [h,hf,eventually_ge_atTop 1] with r hr hg hr₁
  intro β hm T hc hb
  obtain ⟨Y,hY,hc'⟩ := hg β (hm.trans (min_le_right ..)) T hc hb
  refine ⟨Y,hY,?_⟩
  intro A B D hd
  let U := A ∪ B ∪ D ∪ region T (40*r)
  have ha : A ⊆ U := subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hb' : B ⊆ U := subset_union_right.trans (subset_union_left.trans subset_union_left)
  have hd' : D ⊆ U := subset_union_right.trans subset_union_left
  have hy : Y.support ⊆ U := hY.1.trans ((region_mono (by omega)).trans subset_union_right)
  have hu (c) (hu' : c ∈ T) : move c (box (40*r)) ⊆ U :=
    fun _ hi => mem_union_right _ (mem_biUnion.mpr ⟨c,hu',hi⟩)
  have hw (c) (hu' : c ∈ T) : neighborhood (move c (box (2*r))) ⊆ U :=
    (Ramp.neighbor_ball _ _).trans ((cube_mono (by omega)).trans (hu c hu'))
  let X := boxSum (XY.freeState β) r
  have bound (ν : Ramp.Channel.State) (hν : InRegion β U ν)
      (hf : ν = XY.freeState β ∨ ∃ n, ν = sample β n ∧ U ⊆ box n) :
      cmi (Ramp.White.H ν X) (truth B) Y.read (truth A) ≤ ε := by
    refine close hν hw hd ha hb' hd' hy ?_
    have hp (c) (hc₀ : c ∈ T) (W) (hw' : W ⊆ T) :
        cost ν X c r (region W r ∩ move c (box (2*r))) (Planar.Recovery.Block.Screen.clip Y (move c (box (2*r)))) ≤ M * e := by
      have hv := hr β (hm.trans (min_le_left ..)) c (region W r ∩ move c (box (2*r)))
        inter_subset_right (Planar.Recovery.Block.Screen.clip Y (move c (box (2*r)))) inter_subset_right
        (fun _ hi => (hY.2 _ (mem_inter.mp hi).1).1) ν (hf.imp_right (by
          rintro ⟨n,hn,hU⟩
          exact ⟨n,hn,(hu c hc₀).trans hU⟩))
      exact hv.trans (mul_le_mul_of_nonneg_left (hc' c hc₀ W hw') hM.le)
    refine (chain hν hw hd.2.1 hb' hy hp).trans ?_
    refine (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ (m:ℝ)+1 from
      (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right zero_le_one)) (mul_pos hM he).le).trans_eq ?_
    rw [show M * e = ε / ((m:ℝ)+1) from mul_div_cancel₀ _ hM.ne',mul_div_cancel₀ _ (by positivity)]
  refine ⟨bound _ (inRegion_of_gibbs (Detect.Row.of_band β).gibbs _) (Or.inl rfl),?_⟩
  filter_upwards [eventually_subset_box (neighborhood U)] with n hn
  exact bound _ (Detect.Window.Ramp.Budget.Density.in_region _ hn)
    (Or.inr ⟨n,rfl,(subset_neighborhood _).trans hn⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Screen
end
