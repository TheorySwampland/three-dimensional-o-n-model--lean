module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Result

/-! A nearest-neighbor bridge leaving the prescribed region visits
at least one of the six outer faces. Reflection controls each of
these before summing over the two endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Record.Contact
open scoped Classical ENNReal

variable {N r R j : ℕ}

/-- A single escape charges at least one face. -/
private theorem charge (b : Band) {a d : ↥(box N)} (ha : a.val ∈ box R)
    (w : List ↥(box N)) :
    (leaves R ((a.val,d.val),w) : ℝ≥0∞) * Record.Contact.word (nonneg b) N (a.val,d.val) w ≤
      ∑ e : Side, visits (freeGraph (nonneg b) (box N))
        (observedSites (box N) (face 0 R e)) a d w := by
  simp only [Record.Contact.word,dite_eq_left (And.intro a.property d.property),leaves]
  split
  · rw [Nat.cast_zero,zero_mul]
    exact zero_le
  rename_i h
  rw [Nat.cast_one,one_mul]
  by_cases hw : ordinary (freeGraph (nonneg b) (box N)) 1 a d w = 0
  · exact le_trans (le_of_eq hw) zero_le
  obtain ⟨k,hk⟩ := not_forall.mp h
  obtain ⟨hk,hout⟩ := not_imp.mp hk
  have hf := Height.first_of_forall (hit := fun z : ↥(box N) => z.val ∉ box R)
    (good := fun _ => True) hk hout (by simp)
  obtain ⟨u,i,v,rfl,hi,hu,_⟩ := hf.split
  have hne : a ≠ i := by rintro rfl; exact hi ha
  obtain ⟨z,hz,hjump⟩ := ordinary_last_step hne hw
  obtain ⟨e,he⟩ := boundary (o := 0) (x := z.val) (y := i.val) (R := R)
    (by simpa only [sub_zero] using not_not.mp (hu z hz)) (by simpa only [sub_zero] using hi)
    (freeGraph_jump _ _ hjump)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ e))
  rw [visits,ite_eq_right (fun h => h i (by simp) ((mem_observedSites _ _ _).mpr he))]

private theorem escapes (b : Band) {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r)
    (hr : 2*r ≤ R) :
    ∀ᶠ N : ℕ in atTop, (∑' w : List ↥(box N), (leaves R ((x,y),w) : ℝ≥0∞) *
      Record.Contact.word (nonneg b) N (x,y) w) ≤ ENNReal.ofReal (12 * axial (XY.freeState b) R) := by
  filter_upwards [eventually_subset_box (box r),
    eventually_all.mpr (fun e => eventually_all.mpr (overlap_bound b hx hr e)),
    eventually_all.mpr (fun e => eventually_all.mpr (overlap_bound b hy hr e))]
    with N hN ha hd
  let a : ↥(box N) := ⟨x,hN hx⟩
  let d : ↥(box N) := ⟨y,hN hy⟩
  have h (e : Side) :
      through (freeGraph (nonneg b) (box N)) (observedSites (box N) (face 0 R e)) a d ≤
        ENNReal.ofReal (2 * axial (XY.freeState b) R) := by
    have hx' : a.val - 0 ∈ box r := by rw [sub_zero]; exact hx
    have hy' : d.val - 0 ∈ box r := by rw [sub_zero]; exact hy
    refine through_bound _ _ _ _ _ (inner_notMem hx' hr e) (inner_notMem hy' hr e) fun i => ?_
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact ⟨ha e i,hd e i⟩
  have hx' : a.val ∈ box R := Cut.box_subset (by omega : r ≤ R) hx
  refine (tsum_le_tsum (charge b (d := d) hx')).trans ?_
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine (Finset.sum_le_sum fun e _ => h e).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
    mul_nonneg zero_le_two ((free_regular (in_band b.property)).axial_nonneg R))]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Side = 6 by decide,nsmul_eq_mul]
  norm_num
  linarith

noncomputable def farConstant : ℝ := 27 ^ 2 * 12 * (pointDecayConstant * slidingConstant)

theorem farConstant_pos : 0 < farConstant := by
  have hd := pointDecayConstant_pos
  have hs := slidingConstant_pos
  unfold farConstant
  positivity

theorem far_cost (b : Band) (j : ℕ) {C : ℕ} (hC : 2 ≤ C) :
    ∀ᶠ N in atTop, one (nonneg b) j (leaves (N := N) (C*2^j)) ≤
      ENNReal.ofReal (farConstant / C * full b j) := by
  let R : ℕ := 2 ^ j
  have hR : 1 ≤ R := one_le_pow₀ one_le_two
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hh : 1 ≤ C := by omega
  have hp : 0 < (C : ℝ) := Nat.cast_pos.mpr hh
  have hi : 0 ≤ 12 * axial (XY.freeState b) (C*R) :=
    mul_nonneg (by norm_num) ((free_regular (in_band b.property)).axial_nonneg _)
  have hc : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    have hm : (1 : ℝ) ≤ R := by exact_mod_cast hR
    rw [Pressure.box_card]
    push_cast
    exact (pow_le_pow_left₀ (by positivity)
      (show 2 * (R : ℝ) + 1 ≤ 3 * R by linarith) 3).trans_eq (by ring)
  have he := (eventually_all_finset (box R)).mpr fun x hx =>
    (eventually_all_finset (box R)).mpr fun y hy =>
      escapes b hx hy (Nat.mul_le_mul_right R hC)
  filter_upwards [he] with N hn
  refine (one_le (nonneg b) (fun _ _ _ _ => hi) hn).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
    (mul_le_mul_of_nonneg_left (axial_large b hh hR) (by norm_num)) hi (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower b j)
    (div_nonneg farConstant_pos.le (Nat.cast_nonneg C)))
  change _ ≤ farConstant / C * ((R : ℝ)^3 * X b R)
  unfold farConstant
  field_simp
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
