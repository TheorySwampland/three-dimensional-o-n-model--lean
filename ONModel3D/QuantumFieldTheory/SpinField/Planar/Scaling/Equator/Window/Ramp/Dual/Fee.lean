module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Fee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The entropy fee of a finite panel is at most the actual
mutual information of the two recorded vectors. Only finiteness of
the joint relative entropy is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual

open UniqueCFT.Entropy InformationTheory
open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {ν : Channel.State} {X : ℝ} {P : Finset Site} {Y : Panel}

private theorem pull_value {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {p q : Measure α} {a b : Measure β} {f : α → β}
    (hp : MeasurePreserving f p a) (hq : MeasurePreserving f q b) (u : Test β) :
    (u.pull f hp.measurable).value p q = u.value a b := by
  have hm : (∫ x, u.f (f x) ∂q) = ∫ y, u.f y ∂b := by
    rw [← integral_map hq.measurable.aemeasurable u.meas.aestronglyMeasurable, hq.map_eq]
  have hn : (∫ x, Real.exp (u.f (f x)) ∂p) = ∫ y, Real.exp (u.f y) ∂a := by
    rw [← integral_map hp.measurable.aemeasurable u.meas.exp.aestronglyMeasurable, hp.map_eq]
  simp only [Test.value, Test.pull, Test.logMean, Function.comp_apply, hm, hn]

def panel (Y : Panel) (w : Tag → Channel.Vector) (k : ↥Y.support × Fin 2) :=
  w (k.1.val, Y.weight k.1.val) k.2

theorem measurable_panel (Y : Panel) : Measurable (panel Y) :=
  Measurable.of_eval fun k => (measurable_pi_apply k.2).comp
    (measurable_pi_apply (k.1.val, Y.weight k.1.val))

def pair (P : Finset Site) (Y : Panel) (p : Sample) :=
  (panel Y p.2, read P p.1)

theorem pair_base (P : Finset Site) (Y : Panel) :
    MeasurePreserving (pair P Y) base ((noise.map (panel Y)).prod (reference 2 P)) := by
  have hp : MeasurePreserving (panel Y) noise (noise.map (panel Y)) := ⟨measurable_panel _, rfl⟩
  have hr : MeasurePreserving (read (N := 2) P) spins (reference 2 P) :=
    ⟨(continuous_read P).measurable, Measure.infinitePi_map_restrict (fun _ : Site => sphereLaw 2)⟩
  exact (hp.prod hr).comp Measure.measurePreserving_swap

theorem on_pair {u : Test Sample} (hu : Uses same (truth P ∪ Y.read) u.f) :
    ∃ v : Test ((↥Y.support × Fin 2 → ℝ) × Pattern 2 P), u.f = v.f ∘ pair P Y := by
  obtain ⟨σ, _⟩ := (ae_of_all spins (fun _ => True.intro)).exists
  let back := fun p : (↥Y.support × Fin 2 → ℝ) × Pattern 2 P =>
    (fillRegion P σ p.2, fun (j : Tag) (k : Fin 2) =>
      if h : j.1 ∈ Y.support then p.1 (⟨j.1, h⟩, k) else 0)
  have hb : Measurable back := by
    refine (((continuous_fill P σ).measurable.comp measurable_snd).prodMk ?_)
    refine Measurable.of_eval fun j => Measurable.of_eval fun k => ?_
    by_cases h : j.1 ∈ Y.support
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dite_eq_right h]
      exact measurable_const
  refine ⟨u.pull back hb, ?_⟩
  funext p
  change u.f p = u.f (back (pair P Y p))
  apply hu
  intro x hx
  rcases mem_union.mp hx with hl|hr
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    simp [same, back, pair, fillRegion, LayerBridge.Exterior.read, hi]
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    funext k
    simp [back, pair, panel, hi]

variable (hν : IsFreeBoundaryState betaChi ν) (X : ℝ)

include hν in
theorem pair_cost (P : Finset Site) (Y : Panel)
    (hf : klDiv ((law ν X).map (pair P Y))
      (((law ν X).map (fun p => panel Y p.2)).prod (ν.toMeasure.map (read P))) ≠ ⊤) :
    cost same base (law ν X) (truth P ∪ Y.read) ≤
      cost same base (law ν X) Y.read + cost same base (law ν X) (truth P) +
        (klDiv ((law ν X).map (pair P Y))
          (((law ν X).map (fun p => panel Y p.2)).prod (ν.toMeasure.map (read P)))).toReal := by
  let A := noise.map (panel Y)
  let B := reference 2 P
  let q := law ν X
  let R := q.map (fun p => panel Y p.2)
  let S := ν.toMeasure.map (read P)
  let M := q.map (pair P Y)
  have ho : MeasurePreserving (fun p : Sample => panel Y p.2) base A := by
    have hm : MeasurePreserving (panel Y) noise A := ⟨measurable_panel _, rfl⟩
    exact hm.comp measurePreserving_snd
  have hr : MeasurePreserving (fun p : Sample => panel Y p.2) q R := ⟨ho.measurable, rfl⟩
  have hs : MeasurePreserving (fun p : Sample => read P p.1) q S := by
    have hm : MeasurePreserving (read P) ν.toMeasure S := ⟨(continuous_read _).measurable, rfl⟩
    exact hm.comp (spin_law X ν)
  have hp : MeasurePreserving (pair P Y) q M := ⟨(pair_base P Y).measurable, rfl⟩
  have hx : MeasurePreserving Prod.fst M R := by
    refine ⟨measurable_fst, ?_⟩
    rw [show M = q.map (pair P Y) from rfl, Measure.map_map measurable_fst hp.measurable]
    rfl
  have hy : MeasurePreserving Prod.snd M S := by
    refine ⟨measurable_snd, ?_⟩
    rw [show M = q.map (pair P Y) from rfl, Measure.map_map measurable_snd hp.measurable]
    exact hs.map_eq
  have : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hr.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_read (N := 2) P).measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure A :=
    (Measure.isProbabilityMeasure_map_iff (measurable_panel Y).aemeasurable).mpr inferInstance
  apply cost_le
  intro u hu
  obtain ⟨v, he⟩ := on_pair (u := u) hu
  obtain ⟨a,b,h⟩ := v.pair A B hx hy hf
  have hv : u.value base q = v.value (A.prod B) M := by
    rw [← pull_value (pair_base P Y) hp v]
    simp only [Test.value, Test.logMean, Test.pull, he]
  have ha : Uses same Y.read (a.pull _ ho.measurable).f := by
    intro x y hxy
    apply congrArg a.f
    funext k
    have he : x.2 (k.1.val, Y.weight k.1.val) = y.2 (k.1.val, Y.weight k.1.val) :=
      hxy _ (mem_image_of_mem _ k.1.property)
    exact congrFun he k.2
  have hb : Uses same (truth P) (b.pull _ hs.measurable).f := by
    intro x y hxy
    apply congrArg b.f
    funext i
    exact hxy _ ((mem_truth _ _).mpr i.property)
  apply (hv.trans_le h).trans
  rw [← pull_value ho hr a, ← pull_value (base_read P) hs b]
  exact add_le_add (add_le_add ((bounded hν X).le_cost (u := a.pull _ ho.measurable) ha)
    ((bounded hν X).le_cost (u := b.pull _ hs.measurable) hb)) le_rfl

include hν in
theorem panelFee : PanelFee ν X (table hν X) := by
  intro P Y obs μ h hf
  have he : H ν X ∅ = 0 := by
    have hm := marginal hν X ∅
    simpa [truth, Layer.marginalEntropy, windowDensity_apply, conditionalDensity, weight,
      incidentBonds] using hm
  change cmi (H ν X) (truth P) (truth ∅) Y.read ≤ h.toReal
  rw [show truth ∅ = ∅ by simp [truth], cmi, union_empty, empty_union, he]
  have hk : cost same base (law ν X) (truth P ∪ Y.read) ≤
      cost same base (law ν X) Y.read + cost same base (law ν X) (truth P) + h.toReal :=
    pair_cost hν X P Y hf
  unfold H
  rw [sum_union (truth_read P Y)]
  linarith only [hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
