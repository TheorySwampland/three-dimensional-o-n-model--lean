module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Union
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Union
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Placement

/-! Separated planar footprints join without extra completion,
using absolute continuity at one positive thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane.Footprint
open Planar.Recovery.Plane.Local (width width_pos width_tendsto width_antitone)
open Equator.Contact.Outer.Entry (dominated_completed)
open Equator.Contact.Outer.Entry.Union (planar_gap separate_neighborhoods bounded_gap
  interior_parts small_le_neighborhood small_union completed_join)
open UniqueCFT.Entropy.Kosaki (prod_sigma_mono)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Length.Band} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}

theorem J_union (r : Surface.Realization ρ β μ π G
    (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (ha : Vanishing a)
    {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (hbU : Bornology.IsBounded U) (hbV : Bornology.IsBounded V)
    (hd : Disjoint (closure U) (closure V)) :
    J μ (U ∪ V) = J μ U ⊔ J μ V := by
  have hcU := hbU.isCompact_closure
  have hcV := hbV.isCompact_closure
  obtain ⟨d,hd₀,hdist⟩ := planar_gap hcU hd
  obtain ⟨e,he,hc,hsep⟩ := separate_neighborhoods hcU hcV hd
  obtain ⟨q,hq,hqsep⟩ := Planar.Recovery.Block.Unit.positive_gap hc hsep
  have hgap := bounded_gap ha (hc.isBounded.subset subset_closure) hq hqsep
  have hdInfo := dominated_completed (μ := μ)
    (Opening.Joint.dominated r hS hgap)
  let b (n : ℕ) := d * width n
  have hb (n : ℕ) : 0 < b n := mul_pos hd₀ (width_pos n)
  have hbd (n : ℕ) : b n ≤ d := by
    have hw : width n ≤ 1 := (width_antitone (Nat.zero_le n)).trans_eq (by norm_num [width])
    exact mul_le_of_le_one_right hd₀.le hw
  have ht : Tendsto b atTop (𝓝 0) := by
    simpa only [mul_zero] using width_tendsto.const_mul d
  have hanti (W : Set ℂ) : Antitone fun n => small μ W (b n) :=
    fun _ _ h => small_mono Subset.rfl (mul_le_mul_of_nonneg_left (width_antitone h) hd₀.le)
  refine le_antisymm ?_ (sup_le (J_mono subset_union_left) (J_mono subset_union_right))
  refine iSup_le fun W => iSup_le fun hW => ?_
  obtain ⟨hw,hcW,hsW⟩ := hW
  obtain ⟨hW,hWU,hWV⟩ := interior_parts hu hv hw hcW hsW hd
  let C := J μ U ⊔ J μ V
  have hC : C ≤ ambient := sup_le (J_le μ U) (J_le μ V)
  have hL : (⨅ n, small μ (W ∩ U) (b n)) ≤ completed μ C := by
    rw [← J0_eq_iInf μ (W ∩ U) hb ht]
    exact (J0_le_J hWU.1 hWU.2.1 hWU.2.2).trans (le_sup_left.trans (le_completed hC))
  have hR : (⨅ n, small μ (W ∩ V) (b n)) ≤ completed μ C := by
    rw [← J0_eq_iInf μ (W ∩ V) hb ht]
    exact (J0_le_J hWV.1 hWV.2.1 hWV.2.2).trans (le_sup_right.trans (le_completed hC))
  have hDom : @Planar.Recovery.Plane.Contact.Dominated (Field 2) ambient
      (@ProbabilityMeasure.toMeasure (Field 2) ambient μ)
      (small μ (W ∩ U) (b 0)) (small μ (W ∩ V) (b 0)) := by
    intro E hE hzero
    exact hdInfo E (prod_sigma_mono
      (small_le_neighborhood μ inter_subset_right he (b 0))
      (small_le_neighborhood μ inter_subset_right he (b 0)) E hE) hzero
  have hsplit (n : ℕ) : small μ W (b n) = small μ (W ∩ U) (b n) ⊔ small μ (W ∩ V) (b n) :=
    (congrArg (fun T => small μ T (b n)) hW).trans
      (small_union μ (hbd n) (fun x hx y hy => hdist x hx.2 y hy.2))
  refine (?_ : J0 μ W ≤ completed μ C).trans_eq (completed_join μ U V)
  rw [J0_eq_iInf μ W hb ht, iInf_congr hsplit]
  exact Planar.Recovery.Plane.Contact.combine (fun _ => small_le μ _ _) (fun _ => small_le μ _ _)
    (hanti (W ∩ U)) (hanti (W ∩ V)) hDom hL hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry
end
