module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Cut

/-! Combining (8) and (9) of sector/fold.md. We test the two copies of
each face separately. A loss in one copy is paired with the surviving
two-point function in the other, so each step is linear in the quantities
controlled by the face estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint

open Filter MeasureTheory NonGaussian Bridge.Prediction
open StatisticalMechanics.Directional (adjacent mem_adjacent)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ}

private def Admissible (R : ℕ) (e : Side) (t : Site → ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ ∀ y ∈ face 0 R e, t y = 0

private def cost (R : ℕ) (t u : Site → ℝ) : ℝ :=
  (1 - t 0 + (1 - u 0)) + ∑ x ∈ box R, ∑ y ∈ adjacent x,
    (inside R t x * (1 - u y) + (1 - t y) * inside R u x)

/-- Test a single ordered edge with no cost on the losses. -/
private theorem diff_nonneg (hface : FaceBound ν) (e : Side) (x : Site) (hx : x ∈ box R)
    (y : Site) (hy : y ∈ adjacent x) : 0 ≤ twoPoint ν x - twoPoint ν (mirror R e x) := by
  let B (z w : Site) : ℝ := if z = x then if w = y then 1 else 0 else 0
  have hb (z w) : 0 ≤ B z w := by unfold B; split_ifs <;> simp
  have h := hface R e 0 (fun _ _ => 0) B le_rfl (fun _ _ _ _ => le_rfl)
    (fun z _ w _ => hb z w) 0 (fun t _ _ _ => by
      simp only [zero_mul, zero_add]
      exact Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (hb z w) (inside_nonneg R t z))
  simp only [zero_mul, zero_add] at h
  rw [Finset.sum_eq_single_of_mem x hx (fun z _ hz => by simp [B, hz]),
    Finset.sum_eq_single_of_mem y hy (fun w _ hw => by simp [B, hw])] at h
  simpa [B] using h

/-- Replace the second copy using the first as fixed coefficients, then
replace the first using the mirror bounds for the second. -/
private theorem two_copy (hν : IsFreeBoundaryState betaChi ν) (hface : FaceBound ν)
    (e : Side) (d : ℝ) (hd : ∀ t u, Admissible R e t → Admissible R e u → d ≤ cost R t u) :
    d ≤ 2 * (twoPoint ν (mirror R e 0) +
      ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (twoPoint ν x - twoPoint ν (mirror R e x)) * twoPoint ν (mirror R e y - y)) := by
  let g := twoPoint ν (mirror R e 0)
  let D (x : Site) := twoPoint ν x - twoPoint ν (mirror R e x)
  let Y (y : Site) := twoPoint ν (mirror R e y - y)
  have ht (t : Site → ℝ) (ha : Admissible R e t) :
      d - g ≤ 1 * (1 - t 0) + ∑ x ∈ box R, ∑ y ∈ adjacent x,
        (D x * (1 - t y) + Y y * inside R t x) := by
    have hu := hface R e 1 (fun x _ => inside R t x) (fun _ y => 1 - t y)
      zero_le_one (fun x _ _ _ => inside_nonneg _ _ _) (fun _ _ y _ => sub_nonneg.mpr (ha.2.1 y))
      (d - (1 - t 0)) (fun u hu hu' hface' => by
        rw [sub_le_iff_le_add', one_mul, ← add_assoc]
        exact hd t u ha ⟨hu,hu',hface'⟩)
    rw [sub_le_iff_le_add', one_mul] at hu ⊢
    rw [add_left_comm]
    refine hu.trans_eq (congrArg (1 - t 0 + ·) (congrArg (g + ·) ?_))
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      by dsimp [Y,D]; ring
  have h := hface R e 1 (fun x _ => D x) (fun _ y => Y y) zero_le_one
    (diff_nonneg hface e) (fun _ _ _ _ => Threshold.twoPoint_nonneg hν _)
    (d - g) (fun t h₀ h₁ h₂ => ht t ⟨h₀,h₁,h₂⟩)
  rw [sub_le_iff_le_add', one_mul] at h
  refine h.trans_eq ?_
  rw [← add_assoc, ← two_mul, mul_add]
  simp only [D, Y, g, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  ring

private theorem loss_union (t u : Side → ℝ) (ht : ∀ e, t e ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ e, u e ∈ Set.Icc (0:ℝ) 1) (s : Finset Side) :
    1 - ∏ e ∈ s, t e * u e ≤ ∑ e ∈ s, (1 - t e + (1 - u e)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he]
    have hs : 0 ≤ ∑ i ∈ s, (1 - t i + (1 - u i)) :=
      Finset.sum_nonneg fun i _ =>
        add_nonneg (sub_nonneg.mpr (ht i).2) (sub_nonneg.mpr (hu i).2)
    have h₁ := (mul_le_of_le_one_right (ht e).1 (hu e).2).trans (ht e).2
    have h := (mul_le_mul_of_nonneg_left ih (mul_nonneg (ht e).1 (hu e).1)).trans
      (mul_le_of_le_one_left hs h₁)
    linarith only [h, mul_nonneg (sub_nonneg.mpr (ht e).2) (sub_nonneg.mpr (hu e).2)]

/-- The product may be set to zero outside the cube. It is already zero
at every exterior neighbor, which is all the cut estimate sees. -/
private theorem product_cut (d : ℝ)
    (hd : ∀ T : Site → ℝ, 0 ≤ T → T ≤ 1 → (∀ y, y ∉ box R → T y = 0) →
      d ≤ 1 - T 0 + ∑ x ∈ box R, ∑ y ∈ adjacent x, inside R T x * (1 - T y))
    (t u : Side → Site → ℝ) (ht : ∀ e, Admissible R e (t e)) (hu : ∀ e, Admissible R e (u e)) :
    d ≤ ∑ e, cost R (t e) (u e) := by
  let v (y : Site) := ∏ e, t e y * u e y
  let T (y : Site) := if y ∈ box R then v y else 0
  have hp (y : Site) (e : Side) : 0 ≤ t e y * u e y :=
    mul_nonneg ((ht e).1 y) ((hu e).1 y)
  have hle (y : Site) (e : Side) : t e y * u e y ≤ 1 :=
    (mul_le_of_le_one_right ((ht e).1 y) ((hu e).2.1 y)).trans ((ht e).2.1 y)
  have hv (y : Site) : 0 ≤ v y := Finset.prod_nonneg fun e _ => hp y e
  have hTv (y : Site) : T y ≤ v y := by unfold T; split; exact le_rfl; exact hv y
  have h₀ : 0 ≤ T := fun y => by change 0 ≤ T y; unfold T; split; exact hv y; exact le_rfl
  have h₁ : T ≤ 1 := fun y =>
    (hTv y).trans (Finset.prod_le_one₀ (fun e _ => hp y e) (fun e _ => hle y e))
  have htu (e : Side) : T ≤ t e ∧ T ≤ u e := by
    have h (y : Site) : T y ≤ t e y * u e y := by
      refine (hTv y).trans ?_
      simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one₀
        (Finset.subset_univ {e}) (fun i _ => hp y i) (fun i _ _ => hle y i)
    exact ⟨fun y => (h y).trans (mul_le_of_le_one_right ((ht e).1 y) ((hu e).2.1 y)),
      fun y => (h y).trans (mul_le_of_le_one_left ((hu e).1 y) ((ht e).2.1 y))⟩
  have hnear (x : Site) (hx : x ∈ box R) (y : Site) (hy : y ∈ adjacent x) : T y = v y := by
    by_cases h : y ∈ box R
    · exact ite_eq_left h
    have hb : ∃ e, y ∈ face 0 R e := by
      refine boundary (x := x) (by simpa using hx) (by simpa using h) ?_
      obtain ⟨i,hi|hi⟩ := mem_adjacent.mp hy
      · exact ⟨i,.inl hi⟩
      · exact ⟨i,.inr (by rw [hi,sub_add_cancel])⟩
    obtain ⟨e,he⟩ := hb
    rw [show T y = 0 from ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ e) (by rw [(ht e).2.2 y he, zero_mul])).symm
  have hl (y : Site) : 1 - v y ≤ ∑ e, (1 - t e y + (1 - u e y)) :=
    loss_union (fun e => t e y) (fun e => u e y)
      (fun e => ⟨(ht e).1 y, (ht e).2.1 y⟩) (fun e => ⟨(hu e).1 y, (hu e).2.1 y⟩) _
  refine (hd T h₀ h₁ (fun y hy => ite_eq_right hy)).trans ?_
  unfold cost
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · rw [show T 0 = v 0 from ite_eq_left (by simp [box_mem_iff])]
    exact hl 0
  rw [Finset.sum_comm (s := (Finset.univ : Finset Side)) (t := box R)]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [hnear x hx y hy]
  refine (mul_le_mul_of_nonneg_left (hl y) (inside_nonneg R T x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [mul_add, add_comm, mul_comm _ (1 - t e y)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (inside_mono R (htu e).1 x) (sub_nonneg.mpr ((hu e).2.1 y)))
    (mul_le_mul_of_nonneg_left (inside_mono R (htu e).2 x) (sub_nonneg.mpr ((ht e).2.1 y)))

/-- The two weighted estimates imply the six-face inequality on every
cube. The constant absorbs the edge coupling and the two copies. -/
theorem foldBound_of_cut (hν : IsFreeBoundaryState betaChi ν) (hcut : CutBound)
    (hface : FaceBound ν) : FoldBound ν := by
  obtain ⟨C,hC,hcut⟩ := hcut
  have hK : 0 < C + 1 := by positivity
  let d := 1 / (C + 1)
  refine ⟨(C + 1) * 2, by positivity, .of_forall fun R => ?_⟩
  have hlow (T : Site → ℝ) (h₀ : 0 ≤ T) (h₁ : T ≤ 1) (hz : ∀ y, y ∉ box R → T y = 0) :
      d ≤ 1 - T 0 + ∑ x ∈ box R, ∑ y ∈ adjacent x, inside R T x * (1 - T y) := by
    apply (div_le_iff₀' hK).mpr
    refine (hcut R T h₀ h₁ hz).trans ?_
    have hs : 0 ≤ ∑ x ∈ box R, ∑ y ∈ adjacent x, inside R T x * (1 - T y) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (inside_nonneg _ _ _) (sub_nonneg.mpr (h₁ y))
    have ht : 0 ≤ 1 - T 0 := sub_nonneg.mpr (h₁ 0)
    linarith only [hs, mul_nonneg hC.le ht]
  let q (e : Side) := 2 * (twoPoint ν (mirror R e 0) +
    ∑ x ∈ box R, ∑ y ∈ adjacent x,
      (twoPoint ν x - twoPoint ν (mirror R e x)) * twoPoint ν (mirror R e y - y))
  rw [mul_assoc, ← div_le_iff₀' hK, Finset.mul_sum]
  change d ≤ ∑ e, q e
  by_contra! h
  let ε := (d - ∑ e, q e) / 6
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  have hpair (e : Side) : ∃ t u, Admissible R e t ∧ Admissible R e u ∧ cost R t u < q e + ε := by
    by_contra! hbad
    exact (lt_add_of_pos_right (q e) hε).not_ge (two_copy hν hface e (q e + ε) hbad)
  choose t u ht hu hsmall using hpair
  have hlt := (product_cut d hlow t u ht hu).trans_lt
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun e _ => hsmall e))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    show Fintype.card Side = 6 by simp [Side]] at hlt
  norm_num only [Nat.cast_ofNat] at hlt
  dsimp only [ε] at hlt
  linarith only [hlt]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint
end
