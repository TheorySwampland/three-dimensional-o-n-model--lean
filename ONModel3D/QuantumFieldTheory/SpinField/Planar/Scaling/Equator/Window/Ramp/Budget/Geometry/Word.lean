module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Walk

/-! A fixed spatial word determines one set of distinct small cells.
Its order, holding times and multiplicities are irrelevant to the
probability of rejection by the independent sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry

open Finset StatisticalMechanics MeasureTheory ProbabilityTheory
open NonGaussian.Encounter (cube_card)
open scoped ENNReal

variable {J U V B Λ C : Finset Site} {r k : ℕ}

def law (hk : 0 < k) (B : Finset Site) : ProbabilityMeasure (Sample k B) := by
  have := Selection.sample_nonempty (neighbors (B := B)) (choices_nonempty hk)
  exact ⟨uniformOn Set.univ,inferInstance⟩

def visited (r : ℕ) (V : Finset Site) (a : List ↥Λ) :=
  (a.toFinset.filter fun i => i.val ∈ V).image fun i => cell r i.val

theorem visited_subset (hv : V ⊆ U) (a : List ↥Λ) (z : Site) (hz : z ∈ visited r V a) :
    cell k z ∈ blocks r k U := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  rw [cell_comp]
  exact mem_image_of_mem _ (hv (mem_filter.mp hi).2)

def portion (k : ℕ) (C : Finset Site) {B : Finset Site} (i : ↥B) :=
  C.filter fun z => cell k z = i.val

theorem portion_subset (hk : 0 < k) (C : Finset Site) (i : ↥B) :
    portion k C i ⊆ choices k i :=
  fun _ hz => (cell_iff hk).mp (mem_filter.mp hz).2

theorem total_chance (hc : ∀ z ∈ C, cell k z ∈ B) :
    (∑ i : ↥B, Selection.chance (choices k) (portion k C) i) =
      (C.card : ℝ) / (k:ℝ)^3 := by
  have he : C.card = ∑ i : ↥B, (portion k C i).card := by
    rw [card_eq_sum_card_fiberwise (f := cell k) (t := B) hc,← sum_coe_sort B]
    rfl
  simp only [Selection.chance,choices,cube_card,Nat.cast_pow,← sum_div,← Nat.cast_sum,← he]

theorem must_miss (hr : 0 < r) (a : List ↥Λ)
    (ω : Sample k B) (hω : ω ∈ Bridge.Walk.clear (fun ω => J ∪ observed r V ω) a)
    (i : ↥B) (hi : i ∈ ω.1.val) :
    (ω.2 i).val ∉ portion k (visited r V a) i := by
  intro he
  obtain ⟨x,hx,hz⟩ := mem_image.mp (mem_filter.mp he).1
  obtain ⟨hx,hv⟩ := mem_filter.mp hx
  apply hω x (List.mem_toFinset.mp hx)
  refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr
    ⟨hi,mem_image.mpr ⟨x.val,hv,hz⟩⟩,?_⟩)
  rw [location,← hz]
  exact cell_cover hr _

/-- The exponent is uniform in the word and the volume. -/
theorem clear_le (hr : 0 < r) (hk : 0 < k) (hv : V ⊆ U)
    (a : List ↥Λ) {L : ℝ} (h : (∀ i ∈ a, i.val ∉ J) → L ≤ (visited r V a).card) :
    (law hk (blocks r k U)).toMeasure (Bridge.Walk.clear (fun ω => J ∪ observed r V ω) a) ≤
      ENNReal.ofReal (Real.exp (-(L / (k:ℝ)^3 / 2^27))) := by
  by_cases hj : ∀ i ∈ a, i.val ∉ J
  · have hc : ∀ z ∈ visited r V a, cell k z ∈ blocks r k U :=
      visited_subset hv a
    refine le_trans (Selection.probability (N := neighbors (B := blocks r k U))
      neighbor_self neighbor_symm neighbor_card (choices_nonempty hk)
      (portion_subset hk (visited r V a)) _ (must_miss hr a)) ?_
    rw [total_chance hc]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (h hj)
        (by positivity)) (by positivity))))
  have he : Bridge.Walk.clear
      (fun ω : Sample k (blocks r k U) => J ∪ observed r V ω) a = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω => hj fun i hi hJ => hω i hi (mem_union_left _ hJ)
  rw [he,measure_empty]
  exact bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry
end
