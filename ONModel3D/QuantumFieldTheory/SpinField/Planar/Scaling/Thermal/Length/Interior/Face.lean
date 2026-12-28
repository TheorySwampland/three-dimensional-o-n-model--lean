module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Result

/-! The six reflected faces bound the loss in an arbitrary translated
cube. The free law, its predictors and the restricted graph all have
the temperature of the same row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior

open Filter Critical.Drop NonGaussian.Bridge NonGaussian.Bridge.Prediction
open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped ENNReal Topology

variable {β : ℝ} {x y o : Site} {r R : ℕ} {Λ : Finset Site}

theorem reflected (hb : β ∈ Set.Ioc 0 betaChi) (hx : x-o ∈ box r)
    (hr : 2*r ≤ R) (e : Side) (i : Fin 2) :
    ∀ᶠ V : Finset Site in atTop, Face.overlap (XY.freeLaw β V) (face o R e) i x x ≤
      axial (XY.freeState β) R := by
  have hs := free_regular hb
  have he : ∀ z ∈ face o R e, z e.1 = level o R e := fun _ hz => (face_mem.mp hz).2
  have ht := Face.tendsto_overlap hb.1.le (Ω := id) (l := atTop)
    (fun s => eventually_ge_atTop s) (face o R e) i x x
  have hd : spinTwoPoint (XY.freeState β) (axisReflection e.1 (2*level o R e) x - x) ≤
      axial (XY.freeState β) R := by
    refine (hs.le_axial _ e.1).trans (hs.axial_antitone ?_)
    simpa only [Pi.sub_apply,axisReflection,Function.update_self] using (face_gap hx hr e).le
  have hl := (Newton.Contact.overlap_self_le hs he i x).trans
    (div_le_div_of_nonneg_right hd zero_le_two)
  exact (ht.eventually (gt_mem_nhds (hl.trans_lt (half_lt_self (free_axial_pos hb.1 R))))).mono
    fun _ h => h.le

theorem hits (hb : β ∈ Set.Ioc 0 betaChi) (hx : x-o ∈ box r) (hy : y-o ∈ box r)
    (hr : 2*r ≤ R) (e : Side) :
    ∀ᶠ V : Finset Site in atTop, ∀ a b : ↥V, a.val = x → b.val = y →
      through (freeGraph hb.1.le V) (observedSites V (face o R e)) a b ≤
        ENNReal.ofReal (2 * axial (XY.freeState β) R) := by
  filter_upwards [eventually_all.mpr (reflected hb hx hr e),
    eventually_all.mpr (reflected hb hy hr e)] with V ha hb'
  intro a b ea eb
  subst x y
  exact through_bound _ _ _ a b (inner_notMem hx hr e) (inner_notMem hy hr e) fun i => by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact ⟨ha i,hb' i⟩

/-- A path avoiding all the faces can be kept with at least its old
weight after deleting the exterior. -/
theorem word (hb : 0 ≤ β) {a b : ↥Λ} (ha : a.val-o ∈ box R) (w : List ↥Λ) :
    ordinary (freeGraph hb Λ) 1 a b w ≤
      ordinary (freeGraph hb Λ) (restrictRadii Λ (region o R)) a b w +
      ∑ e : Side, visits (freeGraph hb Λ) (observedSites Λ (face o R e)) a b w := by
  by_cases hh : ∀ j ∈ w, j.val-o ∈ box R
  · exact (ordinary_mono _ (restrict_nonneg _ _) (restrict_le _ _)
      (fun i hi => ite_eq_left (mem_region.mpr (hh i hi)))).trans le_self_add
  by_cases hw : ordinary (freeGraph hb Λ) 1 a b w = 0
  · rw [hw]
    exact zero_le
  obtain ⟨j,hj⟩ := not_forall.mp hh
  obtain ⟨hj,hout⟩ := not_imp.mp hj
  have hf := NonGaussian.Height.first_of_forall (hit := fun z : ↥Λ => z.val-o ∉ box R)
    (good := fun _ => True) hj hout (by simp)
  obtain ⟨u,i,v,rfl,hi,hu,_⟩ := hf.split
  have hne : a ≠ i := by rintro rfl; exact hi ha
  obtain ⟨z,hz,hjump⟩ := ordinary_last_step hne hw
  obtain ⟨e,he⟩ := boundary (not_not.mp (hu z hz)) hi (freeGraph_jump _ _ hjump)
  refine (le_trans ?_ (Finset.single_le_sum (f := fun e : Side =>
    visits (freeGraph hb Λ) (observedSites Λ (face o R e)) a b (u ++ i :: v))
    (fun _ _ => zero_le) (Finset.mem_univ e))).trans le_add_self
  rw [visits,ite_eq_right (show ¬∀ j ∈ u ++ i :: v, j ∉ observedSites Λ (face o R e) from
    fun hn => hn i (by simp) ((mem_observedSites _ _ _).mpr he))]

theorem six_faces (hb : β ∈ Set.Ioc 0 betaChi) (hx : x-o ∈ box r) (hy : y-o ∈ box r)
    (hr : 2*r ≤ R) :
    ∀ᶠ V : Finset Site in atTop, ∀ a b : ↥V, a.val = x → b.val = y →
      response (freeGraph hb.1.le V) 1 a b ≤
        response (freeGraph hb.1.le V) (restrictRadii V (region o R)) a b +
          12 * axial (XY.freeState β) R := by
  have hx' := Critical.Cut.box_subset (show r ≤ R by omega) hx
  have hp := (free_axial_pos hb.1 R).le
  filter_upwards [eventually_all.mpr (hits hb hx hy hr)] with V h a b ea eb
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (response_nonneg ..)
    (mul_nonneg (by norm_num) hp)), ENNReal.ofReal_add (response_nonneg ..)
      (mul_nonneg (by norm_num) hp), ← ordinary_total _ zero_le_one,
    ← ordinary_total _ (restrict_nonneg _ _)]
  refine (tsum_le_tsum (word hb.1.le (b := b) (ea.symm ▸ hx' : a.val-o ∈ box R))).trans ?_
  rw [tsum_add,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun e _ => h e a b ea eb).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg zero_le_two hp)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Side = 6 by decide,nsmul_eq_mul]
  norm_num
  linarith

theorem cut (hb : β ∈ Set.Ioc 0 betaChi) (a b : ↥(region o R))
    (ha : a.val-o ∈ box r) (hb' : b.val-o ∈ box r) (hr : 2*r ≤ R) :
    spinTwoPoint (XY.freeState β) (b.val-a.val) ≤
      response (freeGraph hb.1.le (region o R)) 1 a b + 12 * axial (XY.freeState β) R := by
  refine le_of_tendsto (tendsto_freeResponse hb.1.le (Ω := id) (l := atTop)
    (fun s => eventually_ge_atTop s) a.val b.val) ?_
  filter_upwards [eventually_ge_atTop (region o R), six_faces hb ha hb' hr] with V hv h
  let i : ↥V := ⟨a.val,hv a.property⟩
  let j : ↥V := ⟨b.val,hv b.property⟩
  have he := h i j rfl rfl
  rw [restricted_response _ hv i j a.property b.property] at he
  rw [freeResponse,dite_eq_left ⟨i.property,j.property⟩]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
