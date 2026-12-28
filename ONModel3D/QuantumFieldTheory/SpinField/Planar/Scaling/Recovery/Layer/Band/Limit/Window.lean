module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Limit.Event
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Tactic.Linarith

/-! It suffices to control every finite window of the terminal
record. Approximate the optimizing event under the sum of the
true and conditionally independent laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed.Gap.Report (error)
open scoped ENNReal ProbabilityTheory symmDiff

variable {Ω U V Y A : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace A] {C : ℝ}

def window (S : Finset Site) (w : Site → A) : ↥S → A := S.restrict w

theorem measurable_window (S : Finset Site) : Measurable (window (A := A) S) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

private theorem window_bound (P Q : Measure (Y × U × (Site → A)))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (S : Finset Site) (t : Set (Y × U × (↥S → A))), MeasurableSet t →
      (P.map (Prod.map id (Prod.map id (window S)))).real t -
        (Q.map (Prod.map id (Prod.map id (window S)))).real t ≤ C)
    {s : Set (Y × U × (Site → A))} (hs : MeasurableSet s) :
    P.real s - Q.real s ≤ C := by
  let pack (p : Y × U × (Site → A)) (i : Site) := (p.1,p.2.1,p.2.2 i)
  let back (w : Site → Y × U × A) := ((w 0).1,(w 0).2.1,fun i => (w i).2.2)
  have hp : Measurable pack := Measurable.of_eval fun i =>
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd.snd))
  have hb : Measurable back := (measurable_pi_apply (0:Site)).fst.prodMk
    ((measurable_pi_apply (0:Site)).snd.fst.prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i).snd.snd))
  by_contra! hd
  let ε := (P.real s - Q.real s - C)/3
  have hε : 0 < ε := by unfold ε; linarith only [hd]
  let μ := P.map pack + Q.map pack
  let D := measurableCylinders (fun _ : Site => Y × U × A)
  have hD : ∃ F : Set (Set (Site → Y × U × A)), F.Countable ∧ F ⊆ D ∧ μ (⋃₀ F)ᶜ = 0 :=
    ⟨{Set.univ},Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _),by simp⟩
  obtain ⟨t,ht,hq⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hD generateFrom_measurableCylinders.symm (hb hs)
    (ENNReal.ofReal_pos.mpr hε)
  have hm := MeasurableSet.of_mem_measurableCylinders ht
  have near (M : Measure (Y × U × (Site → A))) [IsFiniteMeasure M] (hM : M.map pack ≤ μ) :
      |M.real (pack ⁻¹' t) - M.real s| < ε := by
    have hv : |(M.map pack).real t - (M.map pack).real (back ⁻¹' s)| < ε :=
      (abs_measureReal_sub_le_measureReal_symmDiff hm.nullMeasurableSet
        (hb hs).nullMeasurableSet).trans_lt (ENNReal.toReal_lt_of_lt_ofReal ((hM _).trans_lt hq))
    rw [map_measureReal_apply hp hm, map_measureReal_apply hp (hb hs)] at hv
    exact hv
  have h₁ := (abs_lt.mp (near P (fun _ => le_add_right le_rfl))).1
  have h₂ := (abs_lt.mp (near Q (fun _ => le_add_left le_rfl))).2
  obtain ⟨S,E,hE,rfl⟩ := (mem_measurableCylinders _).mp ht
  let g (p : Y × U × (↥S → A)) (i : ↥S) := (p.1,p.2.1,p.2.2 i)
  have hg : Measurable g := Measurable.of_eval fun i =>
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd.snd))
  have hh := h S _ (hg hE)
  have hw : Measurable (Prod.map (id : Y → Y) (Prod.map (id : U → U) (window (A := A) S))) :=
    measurable_id.prodMap (measurable_id.prodMap (measurable_window _))
  rw [map_measureReal_apply hw (hg hE), map_measureReal_apply hw (hg hE)] at hh
  change P.real (pack ⁻¹' cylinder S E) - Q.real (pack ⁻¹' cylinder S E) ≤ C at hh
  unfold ε at h₁ h₂
  linarith only [h₁,h₂,hh,hd]

theorem map_observed (μ : Measure Ω) {x : Ω → U} {z : Ω → V} {R : Ω → Y}
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    {f : V → A} (hf : Measurable f) :
    (observed μ x z R).map (Prod.map id (Prod.map id f)) = observed μ x (f ∘ z) R := by
  rw [observed, Measure.map_map (measurable_id.prodMap (measurable_id.prodMap hf))
    (hR.prodMk (hx.prodMk hz))]
  rfl

variable [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace A] [Nonempty A]

theorem map_separate [StandardBorelSpace V] [Nonempty V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) {z : Ω → V} {R : Ω → Y}
    (hz : Measurable z) (hR : Measurable R) {f : V → A} (hf : Measurable f) :
    (separate μ x z R).map (Prod.map id (Prod.map id f)) = separate μ x (f ∘ z) R := by
  unfold separate
  rw [← Measure.compProd_map (measurable_id.prodMap hf),
    ← Kernel.map_prod_map _ _ measurable_id hf,Kernel.map_id]
  apply Measure.compProd_congr
  filter_upwards [condDistrib_comp (μ := μ) hR.aemeasurable hz.aemeasurable hf] with y hy
  rw [Kernel.prod_apply,Kernel.prod_apply,hy]

theorem of_windows {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → U} {z : Ω → Site → A} {R : Ω → Y}
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (h : ∀ S : Finset Site, error μ x (window S ∘ z) R ≤ C) :
    error μ x z R ≤ C := by
  obtain ⟨s,hs,he⟩ := witness μ hx hz hR
  have : IsFiniteMeasure (observed μ x z R) := by unfold observed; infer_instance
  have : IsFiniteMeasure (separate μ x z R) := by unfold separate; infer_instance
  rw [he]
  refine window_bound _ _ (fun S t ht => ?_) hs
  rw [map_observed μ hx hz hR (measurable_window S),map_separate μ x hz hR (measurable_window S)]
  exact (difference_le μ hx ((measurable_window S).comp hz) hR ht).trans (h S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
