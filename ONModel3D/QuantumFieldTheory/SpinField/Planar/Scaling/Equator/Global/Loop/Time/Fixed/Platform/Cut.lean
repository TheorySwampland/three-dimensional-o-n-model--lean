module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Platform.Definition
import Mathlib.Tactic.Linarith

/-! # The exact finite change and its central contribution -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform

open Filter MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet TwoSided

variable {S : Finset Site → ℝ} {M l q H k d e R T : ℝ}
    {f g : ℝ → ℝ → ℝ} {a b c u x y : ℝ}

namespace Plateau

variable (h : Plateau f a b R d e k)
include h

theorem account (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (hR : 0 < R) (hT : R ≤ T) (hl : T ≤ l) (hq : 0 < q) (hh : e < H) :
    cutEntropy S (W l q H) (under f b) - cutEntropy S (W l q H) (under f a) =
      (∫ x in Ioc (-l) (-T), column S f a b l q H x) + core S f a b l q H T := by
  have hf := h.toPath
  have hu : band f a b l ⊆ W l q H := by
    intro z hz
    have hl' := h.lower _ (left_mem_Icc.mpr h.order) z.re hz.1.2.le
    have ht' := (h.top _ (right_mem_Icc.mpr h.order) z.re).trans_eq h.last
    exact ⟨hz.1.1,hz.1.2.trans hq,(abs_of_nonneg (hl'.trans hz.2.1)).trans_lt
      (hz.2.2.trans (ht'.trans_lt hh))⟩
  have hw := window_W l q H
  have hd : Disjoint (band f a b l) (under f a) :=
    disjoint_left.mpr fun _ hz hy => (not_lt.mpr hz.2.1) hy
  have hi : IntegrableOn (incoming S f a b l q H) (band f a b l) := by
    let : IsFiniteMeasure (volume.restrict (band f a b l)) :=
      isFiniteMeasure_restrict.mpr (hw.bounded.subset hu).measure_lt_top.ne
    exact Integrable.of_bound (hf.measurable_incoming S l q H).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cutPressure_bound hm _ _ _)
  rw [← cutEntropy_eq_of_inter S (hf.last_region l q H),
    cut_sweep hs ht hm ⟨hf.strip _,hw.bounded.subset hu⟩ (hf.below _) hd
      (hf.measurable_entry l) (hf.no_ties l) hw hu]
  have he' : (∫ z in band f a b l, incoming S f a b l q H z) =
      ∫ x in Ioc (-l) 0, column S f a b l q H x := hf.plane l hi
  refine Eq.trans ?_ (he'.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hf.strip l)] with z hz
    exact cutPressure_eq_of_inter S (hf.region hz q H) z
  have hj : IntegrableOn (column S f a b l q H) (Ioc (-l) 0) := by
    let F (z : ℝ × ℝ) := (Ioc (f a z.1) (f b z.1)).indicator
      (fun y => incoming S f a b l q H (Complex.mk z.1 y)) z.2
    have hF : Measurable F := by
      have hm'' : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioc (f a z.1) (f b z.1)} :=
        (measurableSet_lt ((hf.at_time _).comp measurable_fst) measurable_snd).inter
          (measurableSet_le measurable_snd ((hf.at_time _).comp measurable_fst))
      exact ((hf.measurable_incoming S l q H).comp
        Complex.measurableEquivRealProd.symm.measurable).indicator hm''
    have hi' : Integrable F ((volume.restrict (Ioc (-l) 0)).prod (volume.restrict (Ioc 0 e))) := by
      refine Integrable.of_bound hF.aestronglyMeasurable M (.of_forall fun z => ?_)
      exact (norm_indicator_le_norm_self _ _).trans (by
        rw [Real.norm_eq_abs]
        exact cutPressure_bound hm _ _ _)
    refine hi'.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (∫ y in Ioc 0 e, (Ioc (f a x) (f b x)).indicator
      (fun y => incoming S f a b l q H (Complex.mk x y)) y) = _
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right
      (Ioc_subset_Ioc (h.lower _ (left_mem_Icc.mpr h.order) _ hx.2)
        ((h.top _ (right_mem_Icc.mpr h.order) _).trans_eq h.last))]
    rfl
  have ha : -l ≤ -T := neg_le_neg hl
  have hb : -T ≤ 0 := neg_nonpos.mpr (hR.le.trans hT)
  have hg : Disjoint (Ioc (-l) (-T)) (Ioc (-T) 0) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.1.not_ge hx.2)
  unfold core
  rw [← setIntegral_union hg
    measurableSet_Ioc (hj.mono_set (Ioc_subset_Ioc_right hb)) (hj.mono_set (Ioc_subset_Ioc_left ha)),
    Ioc_union_Ioc_eq_Ioc ha hb]

end Plateau

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Platform
end
