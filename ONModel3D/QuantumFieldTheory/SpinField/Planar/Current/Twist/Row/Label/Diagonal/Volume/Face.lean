module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Spill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Face

/-! Bound the ordinary mass of the discarded words by the
reflected costs of the six faces. For the surviving clock, deleting
all radii outside the box gives its exact finite free reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter Prediction NonGaussian
open Scaling.Thermal.Length.Arrival (four)
open StatisticalMechanics.PhaseDiagram.XY
open Critical.Drop (axial)
open scoped ENNReal

variable {β : ℝ} {R r : ℕ} {o x y : Site} {Λ U : Finset Site}

theorem spill_face (hb : 0 ≤ β) {a b : ↥Λ} (ha : a.val - o ∈ box R) (w : List ↥Λ) :
    spill (freeGraph hb Λ) (restrictRadii Λ (region o R)) a b w ≤
      ∑ e : Side, visits (freeGraph hb Λ) (observedSites Λ (face o R e)) a b w := by
  by_cases hh : ∀ j ∈ w, j.val - o ∈ box R
  · rw [spill, ite_eq_left (show ∀ i ∈ w, restrictRadii Λ (region o R) i = 1 from
      fun i hi => ite_eq_left (mem_region.mpr (hh i hi)))]
    exact zero_le
  have hl : spill (freeGraph hb Λ) (restrictRadii Λ (region o R)) a b w ≤
      ordinary (freeGraph hb Λ) 1 a b w := by
    unfold spill
    split
    · exact zero_le
    · exact le_rfl
  refine hl.trans ?_
  by_cases hw : ordinary (freeGraph hb Λ) 1 a b w = 0
  · rw [hw]
    exact zero_le
  obtain ⟨j,hj⟩ := not_forall.mp hh
  obtain ⟨hj,hout⟩ := not_imp.mp hj
  have hf := Height.first_of_forall (hit := fun z : ↥Λ => z.val - o ∉ box R)
    (good := fun _ => True) hj hout (by simp)
  obtain ⟨u,i,v,rfl,hi,hu,_⟩ := hf.split
  have hne : a ≠ i := by rintro rfl; exact hi ha
  obtain ⟨z,hz,hjump⟩ := ordinary_last_step hne hw
  obtain ⟨e,he⟩ := boundary (not_not.mp (hu z hz)) hi (freeGraph_jump _ _ hjump)
  refine le_trans ?_ (Finset.single_le_sum (f := fun e : Side =>
    visits (freeGraph hb Λ) (observedSites Λ (face o R e)) a b (u ++ i :: v))
    (fun _ _ => zero_le) (Finset.mem_univ e))
  rw [visits, ite_eq_right (show ¬∀ j ∈ u ++ i :: v, j ∉ observedSites Λ (face o R e) from
    fun hn => hn i (by simp) ((mem_observedSites _ _ _).mpr he))]

theorem spill_bound (hb : β ∈ Set.Ioc 0 betaChi) (hx : x-o ∈ box r) (hy : y-o ∈ box r)
    (hr : 2*r ≤ R) :
    ∀ᶠ V : Finset Site in atTop, ∀ a b : ↥V, a.val = x → b.val = y →
      (∑' w, spill (freeGraph hb.1.le V) (restrictRadii V (region o R)) a b w) ≤
        ENNReal.ofReal (12 * axial (freeState β) R) := by
  have hx' := Critical.Cut.box_subset (show r ≤ R by omega) hx
  have hp := (free_axial_pos hb.1 R).le
  filter_upwards [eventually_all.mpr (Interior.hits hb hx hy hr)] with V h a b ea eb
  refine (tsum_le_tsum (spill_face hb.1.le (b := b) (ea.symm ▸ hx' : a.val-o ∈ box R))).trans ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine (Finset.sum_le_sum fun e _ => h e a b ea eb).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg zero_le_two hp)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Side = 6 by decide, nsmul_eq_mul]
  norm_num
  linarith

theorem cut_four (hb : 0 ≤ β) (h : U ⊆ Λ) {a b i : ↥Λ}
    (ha : a.val ∈ U) (hb' : b.val ∈ U) (hi : i.val ∈ U) :
    four (freeGraph hb Λ) a b i i (restrictRadii Λ U) =
      fourPoint (freeLaw β U) i.val i.val a.val b.val := by
  let p : XY.Charge ↥U := evaluation ⟨a.val,ha⟩ * evaluation ⟨b.val,hb'⟩ /
    (evaluation ⟨i.val,hi⟩ * evaluation ⟨i.val,hi⟩)
  have he : evaluation a * evaluation b / (evaluation i * evaluation i) = extendCharge h p := by
    apply DFunLike.ext
    intro z
    rfl
  rw [Jump.four_formula, show restrictRadii Λ U a = 1 from ite_eq_left ha,
    show restrictRadii Λ U b = 1 from ite_eq_left hb',
    show restrictRadii Λ U i = 1 from ite_eq_left hi, Real.sqrt_one, one_mul, one_mul,
    one_mul, one_mul, he, restricted_fourier hb h, fourPoint_swap]
  exact (fourPoint_eq_moment _ (Λ := U) ⟨a.val,ha⟩ ⟨b.val,hb'⟩ ⟨i.val,hi⟩ ⟨i.val,hi⟩).symm

theorem whole_four (hb : 0 ≤ β) (a b i : ↥Λ) :
    four (freeGraph hb Λ) a b i i 1 =
      fourPoint (freeLaw β Λ) i.val i.val a.val b.val := by
  have he : restrictRadii Λ Λ = 1 := funext fun i => ite_eq_left i.property
  rw [← he]
  exact cut_four hb (Finset.Subset.refl Λ) a.property b.property i.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
