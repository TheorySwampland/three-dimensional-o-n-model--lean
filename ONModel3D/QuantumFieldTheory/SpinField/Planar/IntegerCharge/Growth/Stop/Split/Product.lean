module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Combine

/-! The two parts of the failure probability for the product cutoff.
At an exterior neighbor the incident face has depth zero and contributes
both unit losses. Thus a shallow cost of one suffices outside the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split

open NonGaussian Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.Directional (adjacent mem_adjacent)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {R l : ℕ}

private theorem incident {x y : Site} (hx : x ∈ box R) (hy : y ∈ adjacent x)
    (hout : y ∉ box R) : ∃ e, y ∈ face 0 R e ∧ depth R e y = 0 := by
  have h : ∃ e, y ∈ face 0 R e := by
    refine boundary (x := x) (by simpa using hx) (by simpa using hout) ?_
    obtain ⟨i,hi|hi⟩ := mem_adjacent.mp hy
    · exact ⟨i,.inl hi⟩
    · exact ⟨i,.inr (by rw [hi,sub_add_cancel])⟩
  obtain ⟨e,he⟩ := h
  exact ⟨e, he, by rw [depth, (face_mem.mp he).2, sub_self, Int.natAbs_zero]⟩

private theorem origin_depth (hl : 8*l ≤ R) (e : Side) : l < depth R e 0 := by
  simp only [depth, level, Pi.zero_apply, zero_add, sub_zero]
  split <;> omega

/-- The parameters passed to the cut estimate. Deep losses are charged
only at sites in the cube and shallow losses only at incoming edges. -/
theorem product (hl : 8*l ≤ R) (t u : Side → Site → ℝ)
    (ht : ∀ e, Admissible R e (t e)) (hu : ∀ e, Admissible R e (u e)) :
    ∃ T s η : Site → ℝ, 0 ≤ T ∧ T ≤ 1 ∧ (∀ y ∉ box R, T y = 0) ∧
      0 ≤ s ∧ 0 ≤ η ∧ s 0 = 0 ∧ (∀ y ∉ box R, η y = 0) ∧
      (∀ y, 1 - T y ≤ s y + η y) ∧ (∀ e, T ≤ t e ∧ T ≤ u e) ∧
      (∀ x ∈ box R, ∀ y ∈ adjacent x, s y ≤
        ∑ e, if depth R e y ≤ l then 1 - t e y + (1 - u e y) else 0) ∧
      ∀ y ∈ box R, η y = ∑ e, if l < depth R e y then 1 - t e y + (1 - u e y) else 0 := by
  let T (y : Site) := if y ∈ box R then ∏ e, t e y * u e y else 0
  let W (y : Site) (e : Side) := 1 - t e y + (1 - u e y)
  let s (y : Site) := if y ∈ box R then ∑ e, if depth R e y ≤ l then W y e else 0 else 1
  let η (y : Site) := if y ∈ box R then ∑ e, if l < depth R e y then W y e else 0 else 0
  have hp (y : Site) (e : Side) : 0 ≤ t e y * u e y :=
    mul_nonneg ((ht e).1 y) ((hu e).1 y)
  have hq (y : Site) (e : Side) : t e y * u e y ≤ 1 :=
    (mul_le_of_le_one_right ((ht e).1 y) ((hu e).2.1 y)).trans ((ht e).2.1 y)
  have hw (y : Site) (e : Side) : 0 ≤ W y e :=
    add_nonneg (sub_nonneg.mpr ((ht e).2.1 y)) (sub_nonneg.mpr ((hu e).2.1 y))
  have htu (e : Side) : T ≤ t e ∧ T ≤ u e := by
    have h (y : Site) : T y ≤ t e y * u e y := by
      unfold T
      split
      · simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one₀
          (Finset.subset_univ {e}) (fun i _ => hp y i) (fun i _ _ => hq y i)
      · exact hp y e
    exact ⟨fun y => (h y).trans (mul_le_of_le_one_right ((ht e).1 y) ((hu e).2.1 y)),
      fun y => (h y).trans (mul_le_of_le_one_left ((hu e).1 y) ((ht e).2.1 y))⟩
  refine ⟨T,s,η,fun y => ite_nonneg (Finset.prod_nonneg fun i _ => hp y i) le_rfl,
    (htu (0,true)).1.trans (ht _).2.1, fun y hy => ite_eq_right hy,
    fun y => ite_nonneg (Finset.sum_nonneg fun i _ => ite_nonneg (hw y i) le_rfl) zero_le_one,
    fun y => ite_nonneg (Finset.sum_nonneg fun i _ => ite_nonneg (hw y i) le_rfl) le_rfl,
    ?_, fun y hy => ite_eq_right hy, ?_, htu, ?_, fun y hy => ite_eq_left hy⟩
  · rw [show s 0 = _ from ite_eq_left (show (0:Site) ∈ box R by simp [box_mem_iff])]
    exact Finset.sum_eq_zero fun e _ => ite_eq_right (origin_depth hl e).not_ge
  · intro y
    by_cases hy : y ∈ box R
    · simp only [T,s,η,ite_eq_left hy,← Finset.sum_add_distrib]
      refine (loss_union (fun e => t e y) (fun e => u e y)
        (fun e => ⟨(ht e).1 y, (ht e).2.1 y⟩)
        (fun e => ⟨(hu e).1 y, (hu e).2.1 y⟩) _).trans_eq ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases le_or_gt (depth R e y) l with he|he
      · rw [ite_eq_left he, ite_eq_right he.not_gt, add_zero]
      · rw [ite_eq_right he.not_ge, ite_eq_left he, zero_add]
    · simp [T,s,η,hy]
  · intro x hx y hy
    by_cases h : y ∈ box R
    · exact (ite_eq_left h).le
    obtain ⟨e,he,hd⟩ := incident hx hy h
    rw [show s y = 1 from ite_eq_right h]
    refine le_trans ?_ (Finset.single_le_sum
      (fun i _ => ite_nonneg (hw y i) le_rfl) (Finset.mem_univ e))
    unfold W
    rw [ite_eq_left (hd.le.trans (Nat.zero_le _)), (ht e).2.2 y he, (hu e).2.2 y he]
    norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Split
end
