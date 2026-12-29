module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Union.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Completion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Completion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Placement

/-! Positive separation makes the footprint of the union the join
of the individual footprints. Absolute continuity is used at a single
positive thickness before intersecting the small-patch records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Critical Scaling Filter MeasureTheory Set
open NonGaussian (betaChi)
open Recovery.Plane (Realization)
open Recovery.Plane.Footprint
open Recovery.Plane.Local (width width_pos width_tendsto width_antitone)
open Recovery.Strong
open Recovery.Strong.Magnetic (info info_le)
open UniqueCFT.Entropy.Kosaki (prod_sigma_mono)
open scoped Topology

namespace Union

private theorem completed_join (μ : FieldLaw 2) (U V : Set ℂ) :
    completed μ (J μ U ⊔ J μ V) = J μ U ⊔ J μ V := by
  refine completed_eq_of_null_le (sup_le (J_le μ U) (J_le μ V)) ?_
  have hn : completed μ ⊥ ≤ J μ U := by
    rw [← completed_J μ U]
    exact completed_mono bot_le
  exact hn.trans le_sup_left

end Union

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}

/-- The join of two separated planar footprints is already complete
for the field law and equals the footprint of their union. -/
theorem J_union (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    {U V : Set ℂ} (hu : IsOpen U) (hv : IsOpen V)
    (hbU : Bornology.IsBounded U) (hbV : Bornology.IsBounded V)
    (hd : Disjoint (closure U) (closure V)) :
    J μ (U ∪ V) = J μ U ⊔ J μ V := by
  have hcU := hbU.isCompact_closure
  have hcV := hbV.isCompact_closure
  obtain ⟨d,hd₀,hdist⟩ := Union.planar_gap hcU hd
  obtain ⟨e,he,hc,hsep⟩ := Union.separate_neighborhoods hcU hcV hd
  obtain ⟨q,hq,hqsep⟩ := Recovery.Block.Unit.positive_gap hc hsep
  have hgap := Union.bounded_gap ha (hc.isBounded.subset subset_closure) hq hqsep
  have hdInfo := dominated_completed (μ := μ)
    (Recovery.Plane.Contact.dominated r hS hν hgap)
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
  obtain ⟨hW,hWU,hWV⟩ := Union.interior_parts hu hv hw hcW hsW hd
  let C := J μ U ⊔ J μ V
  have hC : C ≤ ambient := sup_le (J_le μ U) (J_le μ V)
  have hL : (⨅ n, small μ (W ∩ U) (b n)) ≤ completed μ C := by
    rw [← J0_eq_iInf μ (W ∩ U) hb ht]
    exact (J0_le_J hWU.1 hWU.2.1 hWU.2.2).trans (le_sup_left.trans (le_completed hC))
  have hR : (⨅ n, small μ (W ∩ V) (b n)) ≤ completed μ C := by
    rw [← J0_eq_iInf μ (W ∩ V) hb ht]
    exact (J0_le_J hWV.1 hWV.2.1 hWV.2.2).trans (le_sup_right.trans (le_completed hC))
  have hDom : @Recovery.Plane.Contact.Dominated (Field 2) ambient
      (@ProbabilityMeasure.toMeasure (Field 2) ambient μ)
      (small μ (W ∩ U) (b 0)) (small μ (W ∩ V) (b 0)) := by
    intro E hE hzero
    exact hdInfo E (prod_sigma_mono
      (Union.small_le_neighborhood μ inter_subset_right he (b 0))
      (Union.small_le_neighborhood μ inter_subset_right he (b 0)) E hE) hzero
  have hsplit (n : ℕ) : small μ W (b n) = small μ (W ∩ U) (b n) ⊔ small μ (W ∩ V) (b n) :=
    (congrArg (fun T => small μ T (b n)) hW).trans
      (Union.small_union μ (hbd n) (fun x hx y hy => hdist x hx.2 y hy.2))
  refine (?_ : J0 μ W ≤ completed μ C).trans_eq (Union.completed_join μ U V)
  rw [J0_eq_iInf μ W hb ht, iInf_congr hsplit]
  exact Recovery.Plane.Contact.combine (fun _ => small_le μ _ _) (fun _ => small_le μ _ _)
    (hanti (W ∩ U)) (hanti (W ∩ V)) hDom hL hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
