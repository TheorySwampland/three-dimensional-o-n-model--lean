module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Layout
import Mathlib.Tactic.Linarith

/-! Convert a common-record conditional information to the increase in
cost against independent Gaussian noise, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites coord)
open White (Tag Sample labels same base)
open Bridge (tags panel table)



variable {Λ S : Finset Site} {D E : Finset White.Tag} {X : ℝ}
    {K L : Type} [Fintype K] [Fintype L]
    {A : Bridge.Channel ↥Λ K} {B : Bridge.Channel ↥Λ L}

variable (a : Bridge.Layout A X D) (b : Bridge.Layout B X E)
    (σ : SpinConfiguration 2)

local notation "T" => NonGaussian.Bridge.Prediction.observedSites Λ S
local notation "G" => NonGaussian.Bridge.freeGraph (le_of_lt (coupling_pos β)) Λ
local notation "μ" => volumeLaw β Λ 0 σ

variable [Coupling β] in
include a b in
theorem fee_le (hd : Disjoint D E) (hs : S ⊆ Λ) :
    Dual.cost White.same White.base (White.law μ X) (White.labels S (D ∪ E)) -
      Dual.cost White.same White.base (White.law μ X) (White.labels S D) ≤
      (∑ j, B.amp j ^ 2 * (A.join B).estimate G T (NonGaussian.Bridge.Prediction.coord (B.color j) (B.atSite j)) 2) / 2 := by
  let l := a.join b hd
  let P := White.law μ X
  let F := change A B G T
  have hf := change_pins A B G T
  have hm := change_meas A B G T
  have he (p : White.Sample) : F (l.project p) =
      l.entry (coupling_pos β).le S p - a.entry (coupling_pos β).le S p := by
    simp only [F,change,Bridge.Layout.entry,l,Bridge.Layout.project_join]
    rfl
  have hp := l.entry_integrable σ (coupling_pos β).le S
  have hq := a.entry_integrable σ (coupling_pos β).le S
  have hi : Integrable (F ∘ l.project) P :=
    (hp.sub hq).congr (ae_of_all _ fun p => (he p).symm)
  have hj : Integrable F ((A.join B).joint G T).toMeasure := by
    have ht : Integrable id (P.map (F ∘ l.project)) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable
        (hm.comp l.project_meas).aemeasurable).mpr hi
    have hx : P.map (F ∘ l.project) = ((A.join B).joint G T).toMeasure.map F :=
      l.projected_law σ (coupling_pos β).le hm hf
    rw [hx] at ht
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mp ht
  refine le_trans ?_ (change_le _ _ _ _ hj)
  rw [← l.integral_project σ (coupling_pos β).le hm hf,
    ← l.fee_eq σ (coupling_pos β).le hs, ← a.fee_eq σ (coupling_pos β).le hs]
  change _ ≤ ∫ p, F (l.project p) ∂P
  simp_rw [he]
  rw [integral_sub hp hq]
  exact le_rfl

variable [Coupling β] in
include a b in
theorem cmi_le (hd : Disjoint D E) (hs : S ⊆ Λ)
    {U V : Finset Label} (h : U ∪ V = White.labels S D) :
    cmi (White.H μ X) U V (E.image Sum.inr) ≤
      (∑ j, B.amp j ^ 2 * (A.join B).estimate G T (NonGaussian.Bridge.Prediction.coord (B.color j) (B.atSite j)) 2) / 2 := by
  let P := White.law μ X
  have hj : Disjoint (U ∪ V) (E.image Sum.inr) := by
    rw [h]
    refine disjoint_left.mpr fun i hi he => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have hj' : j ∈ D := by simpa [White.labels,truth] using hi
    exact disjoint_left.mp hd hj' hj
  have hv : Dual.cost White.same White.base P V ≤ Dual.cost White.same White.base P (V ∪ E.image Sum.inr) := by
    have hn : V ∪ E.image Sum.inr ⊆ White.labels S (D ∪ E) := by
      rw [Bridge.labels_join, ← h]
      exact union_subset_union subset_union_right (Subset.refl _)
    have hl := (a.join b hd).density σ (coupling_pos β).le hs
    have hb : BddAbove (Dual.values White.same White.base P (V ∪ E.image Sum.inr)) := by
      refine ⟨∫ p, (a.join b hd).entry (coupling_pos β).le S p ∂P, ?_⟩
      rintro _ ⟨t,ht,rfl⟩
      exact hl.bound t (ht.mono hn)
    exact Dual.cost_le (fun t ht => le_csSup hb ⟨t,ht.mono subset_union_left,rfl⟩)
  refine le_trans ?_ (fee_le a b σ hd hs)
  rw [Bridge.cmi_excess _ _ (disjoint_union_left.mp hj).1]
  simp only [Bridge.excess, h, Bridge.labels_join]
  dsimp only [P] at hv
  linarith only [hv]

variable [Coupling β] in
theorem panel_le (Y : Panel) (hd : ∀ j ∈ D, j.1 ∈ Λ) (hy : Y.support ⊆ Λ)
    (he : Disjoint D (Bridge.tags Y)) (hs : S ⊆ Λ)
    {U V : Finset Label} (h : U ∪ V = White.labels S D)
    {P M : ℝ} (hp : 0 ≤ P) (hx : 0 < X) (hw : Y.Fits Λ M)
    (hb : ∀ j : ↥Y.support × Fin 2,
      ((Bridge.table D X hd).join (Bridge.panel Y X hy)).estimate G T
        (NonGaussian.Bridge.Prediction.coord j.2 ⟨j.1.val, hy j.1.property⟩) 2 ≤ P) :
    cmi (White.H μ X) U V Y.read ≤ Y.support.card * (M / X) * P := by
  have hc := (cmi_le (β := β)) (Bridge.Layout.of_table D X hd) (Bridge.Layout.of_panel Y X hy) σ he hs h
  rw [Bridge.tags_read] at hc
  refine hc.trans ?_
  have hn (j : ↥Y.support × Fin 2) := mul_le_mul_of_nonneg_left (hb j)
    (sq_nonneg ((Bridge.panel Y X hy).amp j))
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun j _ =>
    (hn j).trans (mul_le_mul_of_nonneg_right (Bridge.panel_sq Y X hy hx hw j) hp))
      zero_le_two).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
