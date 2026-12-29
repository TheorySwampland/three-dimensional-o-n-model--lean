module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Buffer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed positive thickness can be removed after fixing the
screening accuracy and the common report precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Arm.Opening.Guard (Flat)
open Window.Ramp (Panel truth)
open Window.Ramp.Budget.Buffer (part part_union)
open Window.Bridge (tags_apart)
open scoped Classical

theorem trim_reports {ν : Window.Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    {C : ℕ} (hC : 1 ≤ C) {H τ : ℝ} (hH : 0 < H) (hτ : 0 < τ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ᶠ r : ℕ in atTop,
      ∀ {V P Q Z : Finset Site} {Y W : Panel},
      V ⊆ move 0 (box (C*r)) → Flat Z → Disjoint P V →
      Y.Fits V H → W.Fits V H → Disjoint Y.support W.support →
      let E := (Window.Ramp.White.table hν (boxSum ν r)).H
      cmi E (truth P) (truth Z ∪ Y.read) (truth Q) ≤ τ/4 →
      cmi E (truth P) (truth Z ∪ W.read) (truth Y.support) ≤ τ/4 →
      ∃ U : Panel, U.Fits V H ∧
        (∀ x ∈ U.support, w*((C*r : ℕ):ℝ) < |(x 0:ℝ)|) ∧
        cmi E (truth P) (truth Z ∪ U.read) (truth Q) ≤ τ := by
  let M := H * (Critical.slidingConstant * (C:ℝ)^2)
  have hC' : (0:ℝ) < C := Nat.cast_pos.mpr (by omega)
  have hM : 0 < M := mul_pos hH (mul_pos Critical.slidingConstant_pos (pow_pos hC' _))
  obtain ⟨K,η,hK,hη,ht⟩ := Recovery.Relay.Label.thin_screen hν hM
  let z := τ/(2*K)
  have hz : 0 < z := by dsimp [z]; positivity
  let δ := z^(1/η)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hz _
  let w := min 1 (δ/(3*289))
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_ge (1/w)
  refine ⟨w,hw,min_le_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 m)] with r hr
  intro V P Q Z Y W hV hZ hP hY hW hYW E h₁ h₂
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  let R := C*r
  have hrR : r ≤ R := by simpa only [one_mul] using Nat.mul_le_mul_right r hC
  have hR : 1 ≤ R := hr₁.trans hrR
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hwR : 1/(R:ℝ) ≤ w := by
    have h : 1/w ≤ (R:ℝ) := hm.trans (by exact_mod_cast (le_max_right 1 m).trans (hr.trans hrR))
    have := (div_le_iff₀ hw).mp h
    exact (div_le_iff₀ hR').mpr (by simpa only [mul_comm] using this)
  obtain ⟨hY',hW',hScale⟩ := report_precision hν (by omega : 0 < r) hC hV hH.le hY hW
  let near := Y.support.filter (fun x => |(x 0:ℝ)| ≤ w*(R:ℝ))
  let D := part Y near
  let U := part Y (Y.support \ near)
  have hdY : D.support ⊆ Y.support := filter_subset _ _
  have huY : U.support ⊆ Y.support := sdiff_subset
  have hud : Disjoint U.support D.support := disjoint_sdiff.symm
  have huw : Disjoint U.support W.support := hYW.mono_left huY
  have hdw : Disjoint D.support W.support := hYW.mono_left hdY
  have hs : U.read ∪ D.read = Y.read := by
    rw [← part_union,sdiff_union_of_subset (show near ⊆ Y.support from hdY)]
    rfl
  have hcard : (D.support.card:ℝ) ≤ δ*(R:ℝ)^3 := by
    apply (thin_report_volume hR (hY.1.trans hV) hw.le).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hb : w ≤ δ/(3*289) := min_le_right _ _
    have hwδ : 289*(3*w) ≤ δ := by
      have h := (le_div_iff₀ (by norm_num : (0:ℝ) < 3*289)).mp hb
      linarith only [h]
    linarith only [hwR,hwδ]
  have htrim := ht hR (NonGaussian.Threshold.boxSum_pos hν _) hScale hZ
    ⟨huY.trans hY'.1,fun x hx => hY'.2 x (huY hx)⟩
    ⟨hdY.trans hY'.1,fun x hx => hY'.2 x (hdY hx)⟩ hW'
    (tags_apart huw) (tags_apart hud) (tags_apart hdw.symm) (hP.mono_right hY.1)
    hdw hs hδ.le hcard h₁ h₂
  have hpow : δ^η = z := by
    dsimp [δ]
    rw [← Real.rpow_mul hz.le,div_mul_cancel₀ _ hη.ne',Real.rpow_one]
  have hprice : K*δ^η = τ/2 := by
    rw [hpow]
    dsimp [z]
    calc
      _ = (τ/2)*(K/K) := by ring
      _ = _ := by rw [div_self hK.ne',mul_one]
  refine ⟨U,⟨huY.trans hY.1,fun x hx => hY.2 x (huY hx)⟩,?_,?_⟩
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hx,h⟩)
  · linarith only [htrim,hprice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
