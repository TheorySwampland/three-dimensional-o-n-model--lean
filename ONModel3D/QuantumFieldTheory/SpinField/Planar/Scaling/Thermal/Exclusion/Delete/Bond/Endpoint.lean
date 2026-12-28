module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Loss

/-! A local record counts the signed clusters touching the observation
window and reaching a specified rim, on the internal bonds of one
finite annulus. The mass test uses precisely the sites of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open StatisticalMechanics PhaseDiagram MeasureTheory
open Stress.Fixed.Gap
open Colour (Leg)
open XY.Current (mem_internal)

variable {A : Finset Site} {t : ℝ} {n : ℕ}

/-- The sites on the inside of an interface, including both rims of
an annulus. All paths to the rim stay in the sampled subgraph. -/
def rim (A : Finset Site) : Set Site :=
  {x | x ∈ A ∧ ∃ e : LatticeBond,
    (e.1 = x ∧ target e ∉ A) ∨ (target e = x ∧ e.1 ∉ A)}

def signed (k : Leg) (x : Site) (σ : SpinConfiguration 2) : Prop :=
  if k.2 then 0 < (σ x).val k.1 else (σ x).val k.1 < 0

def record (A : Finset Site) (t : ℝ) (n : ℕ) (ω : Sample) : Colour.Local where
  cluster := labels A ω
  active k := {x | x ∈ sites t n ∧ signed k x ω.1 ∧
    ∃ y ∈ rim A, Arm.connected (restrict A ω) k.1 x y}

theorem refines {D : Finset Site} (h : A ⊆ D) (t : ℝ) (n : ℕ) (ω : Sample) :
    (record A t n ω).Refines (labels D ω) :=
  fun _ _ _ => connected_mono h

theorem measurable_signed (k : Leg) (x : Site) :
    MeasurableSet {ω : Sample | signed k x ω.1} := by
  have hc : Continuous (fun σ : SpinConfiguration 2 => (σ x).val k.1) := by fun_prop
  have hm : Measurable (fun ω : Sample => (ω.1 x).val k.1) :=
    hc.measurable.comp measurable_fst
  unfold signed
  cases h : k.2
  · exact measurableSet_lt hm measurable_const
  · exact measurableSet_lt measurable_const hm

theorem measurable_active (A : Finset Site) (t : ℝ) (n : ℕ) (k : Leg) (x : Site) :
    MeasurableSet {ω | x ∈ (record A t n ω).active k} := by
  let S : Set (Arm.BondState A) := {v | ∃ y ∈ rim A, Arm.connected v k.1 x y}
  exact (MeasurableSet.const (x ∈ sites t n)).inter ((measurable_signed k x).inter
    (measurable_restrict A (Set.to_countable S).measurableSet))

theorem measurable_mass (A : Finset Site) (t : ℝ) (n : ℕ) (k : Leg) (z : Site) :
    Measurable fun ω => Colour.mass (labels A ω) (fun _ => labels A ω k.1 z) t n ω.1 k := by
  refine Finset.measurable_sum _ fun x _ =>
    Measurable.ite (measurableSet_eq_fun (measurable_labels A k.1 x.val)
      (measurable_labels A k.1 z)) ?_ measurable_const
  have hc : Continuous (fun σ : SpinConfiguration 2 => Colour.leg t n σ k x.val) := by
    unfold Colour.leg
    fun_prop
  exact hc.measurable.comp measurable_fst

theorem measurable_endpoint (A : Finset Site) (t : ℝ) (n : ℕ) (b : ℝ) :
    MeasurableSet (Wall.endpoint Prod.fst (record A t n) t n b) := by
  simp only [Wall.endpoint, Colour.Local.Good, Set.ofPred_forall, Set.ofPred_exists,
    Set.ofPred_and]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun z =>
    (measurable_active A t n k z).inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun x => (measurable_active A t n k x).imp
      (measurableSet_eq_fun (measurable_labels A k.1 x) (measurable_labels A k.1 z))
  · exact (measurable_signed k z).inter (measurableSet_le measurable_const
      (measurable_mass A t n k z))

private theorem good_congr {σ τ : SpinConfiguration 2} {a : Colour.Local}
    (hs : ∀ x ∈ sites t n, σ x = τ x)
    (ha : ∀ k x, x ∈ a.active k → x ∈ sites t n) {b : ℝ} (h : a.Good t n b σ) :
    a.Good t n b τ := by
  intro k
  obtain ⟨z, hz, hu, hsign, hmass⟩ := h k
  refine ⟨z, hz, hu, ?_, hmass.trans_eq ?_⟩
  · rwa [← hs z (ha k z hz)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Colour.leg, hs x.val x.property]

/-- The success event is observable from a single protected record. -/
theorem local_endpoint (hs : sites t n ⊆ A) (b : ℝ) :
    Local A (Wall.endpoint Prod.fst (record A t n) t n b) := by
  refine ⟨measurable_endpoint _ _ _ _, fun ω ξ hx he => ?_⟩
  have hr : restrict A ω = restrict A ξ := by
    funext i e
    obtain ⟨hu, hv⟩ := mem_internal.mp e.property
    exact he i _ hu hv
  have hσ (x) (h : x ∈ sites t n) : ω.1 x = ξ.1 x := hx x (hs h)
  have hrec : record A t n ω = record A t n ξ := by
    unfold record labels
    rw [hr]
    congr 1
    funext k
    ext x
    by_cases h : x ∈ sites t n
    · simp [h, signed, hσ x h]
    · simp [h]
  change (record A t n ω).Good t n b ω.1 ↔ (record A t n ξ).Good t n b ξ.1
  rw [hrec]
  have ha (k x) (h : x ∈ (record A t n ξ).active k) : x ∈ sites t n := h.1
  exact ⟨good_congr hσ ha, good_congr (fun x h => (hσ x h).symm) ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end
