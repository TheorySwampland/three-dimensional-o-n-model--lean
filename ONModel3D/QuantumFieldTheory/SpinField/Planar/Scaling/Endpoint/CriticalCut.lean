module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Simon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Volume
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Box
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Triangle.Shift
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Terminal

/-! The critical cut inequality of sector/fold.md (8). First exhaust the
free graph at each fixed sink. A remote sequence with unit displacement
ratios then removes all sink factors in the finite cut sum at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open Filter NonGaussian Bridge
open StatisticalMechanics.Directional (adjacent mem_adjacent)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open NonGaussian.Threshold (betaChi_pos)
open scoped Topology

variable {R : ℕ} {t : Site → ℝ} {Λ : Finset Site}

private theorem jump_bound (h : box R ⊆ Λ) (F : Site → Site → ℝ)
    (hF : ∀ x y, 0 ≤ F x y) (hz : ∀ x ∉ box R, ∀ y, F x y = 0) :
    (∑ u, ∑ v, (freeGraph betaChi_pos.le Λ).jump u v * F u.val v.val) ≤
      3 * betaChi * ∑ x ∈ box R, ∑ y ∈ adjacent x, F x y := by
  rw [← Chain.Lattice.sum_inside h (F := fun x => ∑ y ∈ adjacent x, F x y)
    (fun x hx => Finset.sum_eq_zero fun y _ => hz x hx y), Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hn := Finset.sum_nonneg (s := adjacent u.val) fun y _ => hF u.val y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (freeGraph_sum_jump_le betaChi_pos.le Λ u) hn)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hj : (freeGraph betaChi_pos.le Λ).jump u v = 0
  · rw [hj, zero_mul, zero_mul]
  have hv : v.val ∈ adjacent u.val := by
    obtain ⟨i, hi⟩ := freeGraph_jump betaChi_pos.le Λ hj
    exact mem_adjacent.mpr ⟨i, hi.imp_right fun he => eq_sub_of_add_eq he.symm⟩
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun y _ => hF u.val y) hv)
    (Graph.jump_nonneg _ u v)

/-- Outside the cutoff box the terminal radius vanishes. Inside, the
remaining response is independent of the larger free volume. -/
private theorem response_inside (h : box R ⊆ Λ) (hs : ∀ x ∉ box R, t x = 0)
    (ho : (0 : Site) ∈ Λ) (u : ↥Λ) :
    response (freeGraph betaChi_pos.le Λ) (fun i => t i.val) ⟨0, ho⟩ u = inside R t u.val := by
  have hz : (0 : Site) ∈ box R := by simp [box, Fintype.mem_piFinset]
  by_cases hu : u.val ∈ box R
  · rw [inside, dite_eq_left ⟨hz, hu⟩]
    exact response_restrict betaChi_pos.le h t hs _ _ hz hu
  · simp [inside, hu, response, hs _ hu]

private theorem finite_cut (h : box R ⊆ Λ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hs : ∀ x ∉ box R, t x = 0) {b : Site} (hb : b ∉ box R) (hb' : b ∈ Λ) :
    freeResponse betaChi_pos.le Λ 0 b ≤ (1 - t 0) * freeResponse betaChi_pos.le Λ 0 b +
      3 * betaChi * ∑ x ∈ box R, ∑ y ∈ adjacent x,
        inside R t x * (1 - t y) * freeResponse betaChi_pos.le Λ y b := by
  have ho : (0 : Site) ∈ Λ := h (by simp [box, Fintype.mem_piFinset])
  let F := fun x y => inside R t x * (1 - t y) * freeResponse betaChi_pos.le Λ y b
  have hF (x y) : 0 ≤ F x y := by
    refine mul_nonneg (mul_nonneg (inside_nonneg _ _ _) (sub_nonneg.mpr (h1 y))) ?_
    unfold freeResponse
    split
    · exact response_nonneg _ _ _ _
    · exact le_rfl
  have hz (x) (hx : x ∉ box R) (y) : F x y = 0 := by simp [F, inside, hx]
  have hc := simon (freeGraph betaChi_pos.le Λ) (fun i => t i.val)
    (fun i => h0 i.val) (fun i => h1 i.val) ⟨0, ho⟩ ⟨b, hb'⟩ (hs b hb)
  rw [freeResponse, dite_eq_left ⟨ho, hb'⟩]
  refine hc.trans (add_le_add le_rfl (le_trans (le_of_eq ?_) (jump_bound h F hF hz)))
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [response_inside h hs ho u]
  simp only [F, freeResponse, dite_eq_left (And.intro v.property hb'), mul_assoc]

private theorem free_cut (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hs : ∀ x ∉ box R, t x = 0) {b : Site} (hb : b ∉ box R) :
    spinTwoPoint (freeState betaChi) b ≤ (1 - t 0) * spinTwoPoint (freeState betaChi) b +
      3 * betaChi * ∑ x ∈ box R, ∑ y ∈ adjacent x,
        inside R t x * (1 - t y) * spinTwoPoint (freeState betaChi) (b - y) := by
  have ht := tendsto_freeResponse betaChi_pos.le StatisticalMechanics.eventually_subset_box
  have hlim := ht 0 b
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim ((hlim.const_mul _).add (Tendsto.const_mul _
    (tendsto_finsetSum (box R) fun x _ => tendsto_finsetSum (adjacent x) fun y _ =>
      (ht y b).const_mul (inside R t x * (1 - t y))))) ?_
  filter_upwards [StatisticalMechanics.eventually_subset_box (insert b (box R))] with n hn
  exact finite_cut (fun x hx => hn (Finset.mem_insert_of_mem hx)) h0 h1 hs hb
    (hn (Finset.mem_insert_self _ _))

/-- A fixed finite family of shifts of the sink has limiting two-point
ratio one, so the Simon bound leaves a positive total cost on every cut. -/
theorem cutBound : CutBound := by
  refine ⟨3 * betaChi, mul_pos (by norm_num) betaChi_pos, fun R t h0 h1 hs => ?_⟩
  obtain ⟨b, hb, hr⟩ := Arm.exists_shift_sequence
  have ht := tendsto_finsetSum (box R) fun x _ => tendsto_finsetSum (adjacent x) fun y _ =>
    (hr (-y)).const_mul (inside R t x * (1 - t y))
  simp only [mul_one, ← sub_eq_add_neg] at ht
  refine ge_of_tendsto ((ht.const_mul (3 * betaChi)).const_add (1 - t 0)) ?_
  have hout : ∀ᶠ x in cofinite, x ∉ box R := by
    simp only [eventually_cofinite, not_not]
    exact (box R).finite_toSet
  filter_upwards [hb.eventually hout] with j hj
  have hp := Arm.spinTwoPoint_pos betaChi_pos (b j)
  have h := div_le_div_of_nonneg_right (free_cut h0 h1 hs hj) hp.le
  rw [div_self hp.ne', add_div, mul_div_cancel_right₀ _ hp.ne'] at h
  simpa only [mul_div_assoc, Finset.sum_div] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
