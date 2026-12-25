module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! Sums over a box of the propagator and its powers and of the transverse two-point
function in the field, plateau/row.md (2) and summable/contact.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (contactWeight contactWeight_nonneg contactWeight_row
  contactWeight_shell mem_box_norm sub_mem_double_box)
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal (contactWeight_sq_row)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j k : Fin N}

theorem kernel_le (h : Threshold.BoundaryState β ν) (x y : Site) :
    kernel ν.toMeasure i j x y ≤ 750 * contactWeight (x - y) := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr N.pos
  have hp := (h.point (y - x)).2
  rw [dist_zero_right, norm_sub_rev] at hp
  rw [kernel_charge h.stationary, Growth.charge_one h.stationary h.isotropic]
  calc 2 / (N : ℝ) * spinTwoPoint ν (y - x) ≤ 2 * (375 / (1 + ‖x - y‖)) :=
        mul_le_mul (div_le_self zero_le_two hN) hp (h.point _).1 zero_le_two
    _ = _ := by rw [contactWeight]; ring

variable {M R : ℕ} {B : Finset Site}

private theorem side_le (hR : 1 ≤ R) (p : ℕ) :
    (2 * (M * R : ℕ) + 1 : ℝ) ^ p ≤ (2 * M + 1) ^ p * (R : ℝ) ^ p := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  push_cast
  linarith

theorem kernel_row (h : Threshold.BoundaryState β ν) (hb : ∀ x y, 0 ≤ kernel ν.toMeasure i j x y)
    (hR : 1 ≤ R) (hB : B ⊆ box (M * R)) {x : Site} (hx : x ∈ box (M * R)) :
    ∑ y ∈ B, kernel ν.toMeasure i j x y ≤ 19500 * (2 * M + 1) ^ 2 * R ^ 2 := by
  calc _ ≤ ∑ y ∈ box (M * R), 750 * contactWeight (x - y) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ => hb x y).trans
          (Finset.sum_le_sum fun y _ => kernel_le h x y)
    _ ≤ 750 * (26 * ((2 * M + 1) ^ 2 * R ^ 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((contactWeight_row hx).trans
          (mul_le_mul_of_nonneg_left (side_le hR 2) (by norm_num))) (by norm_num)
    _ = _ := by ring

theorem kernel_sq_row (h : Threshold.BoundaryState β ν)
    (hb : ∀ x y, 0 ≤ kernel ν.toMeasure i j x y)
    (hR : 1 ≤ R) (hB : B ⊆ box (M * R)) {x : Site} (hx : x ∈ box (M * R)) :
    ∑ y ∈ B, kernel ν.toMeasure i j x y ^ 2 ≤ 14625000 * (2 * M + 1) * R := by
  calc _ ≤ ∑ y ∈ box (M * R), (750 : ℝ) ^ 2 * contactWeight (x - y) ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ => sq_nonneg _).trans
          (Finset.sum_le_sum fun y _ => by
            rw [← mul_pow]; exact pow_le_pow_left₀ (hb x y) (kernel_le h x y) 2)
    _ ≤ 750 ^ 2 * (26 * ((2 * M + 1) ^ 1 * R ^ 1)) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((contactWeight_sq_row hx).trans
          (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by norm_num)
        simpa only [pow_one] using side_le hR 1
    _ = _ := by ring

/-- The third power of the weight sums to a logarithm. -/
theorem weight_cube_box (r : ℕ) :
    ∑ x ∈ box r, contactWeight x ^ 3 ≤ 27 * (1 + Real.log (r + 1)) := by
  have hs : ∑ x ∈ box r, contactWeight x ^ 3 ≤ 1 + 26 * ∑ n ∈ Finset.range r, (n + 1 : ℝ)⁻¹ := by
    induction r with
    | zero =>
      refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) fun x _ => pow_le_one₀ (contactWeight_nonneg x)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _)))).trans ?_
      simp [Pressure.box_card]
    | succ r ih =>
      rw [← Finset.sum_sdiff (Pressure.box_succ r), Finset.sum_range_succ, mul_add]
      have h1 : ∑ x ∈ box (r + 1) \ box r, contactWeight x ^ 3 ≤ 26 * (r + 1 : ℝ)⁻¹ := by
        calc _ ≤ ∑ x ∈ box (r + 1) \ box r, contactWeight x * ((r + 1 : ℝ)⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun x hx => ?_
              have ht := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hx).2)
              have hw : contactWeight x ≤ (r + 1 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
              rw [pow_succ']
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (contactWeight_nonneg x) hw 2)
                (contactWeight_nonneg x)
          _ ≤ 26 * (r + 1 : ℝ) * ((r + 1 : ℝ)⁻¹) ^ 2 := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (contactWeight_shell r) (by positivity)
          _ = _ := by field_simp
      linarith
  have hh := harmonic_le_one_add_log r
  rw [harmonic] at hh
  push_cast at hh
  have hl : Real.log r ≤ Real.log (r + 1) := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp
    · exact Real.log_le_log (by exact_mod_cast hr) (by linarith)
  have h0 : 0 ≤ Real.log (r + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
  linarith

theorem kernel_cube_row (h : Threshold.BoundaryState β ν)
    (hb : ∀ x y, 0 ≤ kernel ν.toMeasure i j x y)
    (hR : 1 ≤ R) (hB : B ⊆ box (M * R)) {x : Site} (hx : x ∈ box (M * R)) :
    ∑ y ∈ B, kernel ν.toMeasure i j x y ^ 3 ≤
      750 ^ 3 * 27 * (1 + Real.log (2 * M + 1)) * (1 + Real.log R) := by
  have hi : Set.InjOn (fun y => x - y) (B : Set Site) := fun _ _ _ _ e => sub_right_injective e
  have hs : B.image (fun y => x - y) ⊆ box (2 * (M * R)) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact sub_mem_double_box hx (hB hy)
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : 0 ≤ Real.log R := Real.log_nonneg hR'
  have h2 : 0 ≤ Real.log (2 * M + 1) := Real.log_nonneg (by linarith)
  have h3 : Real.log ((2 * (M * R) : ℕ) + 1) ≤ Real.log (2 * M + 1) + Real.log R := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith
  calc _ ≤ ∑ y ∈ B, (750 : ℝ) ^ 3 * contactWeight (x - y) ^ 3 := Finset.sum_le_sum fun y _ => by
        rw [← mul_pow]; exact pow_le_pow_left₀ (hb x y) (kernel_le h x y) 3
    _ = 750 ^ 3 * ∑ z ∈ B.image (fun y => x - y), contactWeight z ^ 3 := by
        rw [← Finset.mul_sum, Finset.sum_image hi]
    _ ≤ 750 ^ 3 * (27 * (1 + Real.log ((2 * (M * R) : ℕ) + 1))) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hs fun z _ _ =>
          pow_nonneg (contactWeight_nonneg z) 3).trans (weight_cube_box _)) (by norm_num)
    _ ≤ _ := by
        rw [mul_assoc (750 ^ 3 * 27), mul_assoc (750 ^ 3)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
        nlinarith [mul_nonneg h1 h2]

/-- The bounds of a window of one scale, with one constant for all scales. -/
structure Estimates (K : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N)
    (M R : ℕ) (f : Site → ℝ) (B : Finset Site) : Prop where
  reach_sq : ∀ x ∈ box (M * R), reach ν.toMeasure i j (box (M * R)) f x ^ 2 ≤ K / R
  kernel : ∀ x ∈ B, ∑ y ∈ B, kernel ν.toMeasure i j x y ≤ K * R ^ 2
  kernel_sq : ∀ x ∈ B, ∑ y ∈ B, Contact.kernel ν.toMeasure i j x y ^ 2 ≤ K * R
  kernel_cube : ∀ x ∈ B, ∑ y ∈ B, Contact.kernel ν.toMeasure i j x y ^ 3 ≤ K * (1 + Real.log R)
  lateral : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ B,
    ∑ y ∈ B, lateral ν.toMeasure i j (box (M * R)) f t x y ≤ K * R ^ 2
  leak : leak ν.toMeasure i j (box (M * R)) f B ≤
    K * R * deficit ν.toMeasure i j (box (M * R)) f
  touch : touch ν.toMeasure i j (box (M * R)) f B ≤ K * R
  card : (B.card : ℝ) ≤ K * R ^ 3

theorem reach_window {C : ℝ} (h : Threshold.BoundaryState β ν) (hR : 1 ≤ R)
    (hb : Bounds C ν.toMeasure i j k (box (M * R))) {f : Site → ℝ} (hf : IsWindow M R f)
    {x : Site} (hx : x ∈ box (M * R)) :
    reach ν.toMeasure i j (box (M * R)) f x ≤ M * (19500 * (2 * M + 1) ^ 2) / √R := by
  have hq : 0 < √(R : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hR)
  have hq2 : (R : ℝ) = √(R : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg R)).symm
  rw [reach_eq]
  calc _ ≤ ∑ y ∈ box (M * R), M / √R ^ 5 * kernel ν.toMeasure i j x y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hf.height y) (hb.kernel_nonneg x y)
    _ ≤ M / √R ^ 5 * (19500 * (2 * M + 1) ^ 2 * R ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (kernel_row h hb.kernel_nonneg hR subset_rfl hx)
          (by positivity)
    _ = _ := by
        generalize √(R : ℝ) = q at hq hq2
        rw [hq2]
        field_simp

/-- All the bounds hold with a constant depending on the height and the lower bound only. -/
theorem exists_estimates (C : ℝ) (h : Threshold.BoundaryState β ν) (M : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℕ, 1 ≤ R → Bounds C ν.toMeasure i j k (box (M * R)) →
      ∀ f : Site → ℝ, IsWindow M R f → ∀ B ⊆ box (M * R), (∀ x ∈ B, c / √R ^ 5 ≤ f x) →
        Estimates K ν i j M R f B := by
  set A : ℝ := 19500 * (2 * M + 1) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set W : ℝ := M * A with hW
  have hW0 : 0 ≤ W := by positivity
  set Q : ℝ := 750 ^ 3 * 27 * (1 + Real.log (2 * M + 1)) with hQ
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ Real.log (2 * M + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])
    positivity
  refine ⟨1 + W ^ 2 + A + 14625000 * (2 * M + 1) + W / c + W ^ 3 / c + (2 * M + 1) ^ 3 * W ^ 4 +
    (2 * M + 1) ^ 3 + Q, ?_, fun R hR hb f hf B hB hl => ?_⟩
  · have : 0 ≤ W ^ 2 + A + 14625000 * (2 * M + 1) + W / c + W ^ 3 / c +
      (2 * M + 1) ^ 3 * W ^ 4 + (2 * M + 1) ^ 3 + Q := by positivity
    linarith
  set K : ℝ := 1 + W ^ 2 + A + 14625000 * (2 * M + 1) + W / c + W ^ 3 / c +
    (2 * M + 1) ^ 3 * W ^ 4 + (2 * M + 1) ^ 3 + Q with hK
  have a1 : 0 ≤ W ^ 2 := by positivity
  have a2 : (0 : ℝ) ≤ 14625000 * (2 * M + 1) := by positivity
  have a3 : 0 ≤ W / c := by positivity
  have a4 : 0 ≤ W ^ 3 / c := by positivity
  have a5 : 0 ≤ (2 * M + 1 : ℝ) ^ 3 * W ^ 4 := by positivity
  have a6 : (0 : ℝ) ≤ (2 * M + 1) ^ 3 := by positivity
  set q : ℝ := √(R : ℝ) with hqR
  have hq : 0 < q := Real.sqrt_pos.mpr (by exact_mod_cast hR)
  have hq2 : q ^ 2 = R := Real.sq_sqrt (Nat.cast_nonneg R)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hr0 := hb.reach_nonneg f hf.nonneg
  have hr (x : Site) (hx : x ∈ box (M * R)) :
      reach ν.toMeasure i j (box (M * R)) f x ≤ W / q := reach_window h hR hb hf hx
  have hcard : (B.card : ℝ) ≤ (2 * M + 1) ^ 3 * R ^ 3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hB)).trans ?_
    rw [Pressure.box_card]
    exact_mod_cast side_le (M := M) hR 3
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun t ht x hx => ?_, ?_, ?_, ?_⟩
  · calc _ ≤ (W / q) ^ 2 := pow_le_pow_left₀ (hr0 x) (hr x hx) 2
      _ = W ^ 2 / R := by rw [div_pow, hq2]
      _ ≤ K / R := div_le_div_of_nonneg_right (by linarith) hR0.le
  · exact (kernel_row h hb.kernel_nonneg hR hB (hB hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (kernel_sq_row h hb.kernel_nonneg hR hB (hB hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hlR : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
    exact (kernel_cube_row h hb.kernel_nonneg hR hB (hB hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · have hn (y : Site) := hb.lateral_nonneg f hf.nonneg t ht x y
    have h1 : c / q ^ 5 * ∑ y ∈ B, Contact.lateral ν.toMeasure i j (box (M * R)) f t x y ≤ W / q := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ y ∈ B, Contact.lateral ν.toMeasure i j (box (M * R)) f t x y * f y :=
            Finset.sum_le_sum fun y hy => by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hl y hy) (hn y)
        _ ≤ ∑ y ∈ box (M * R), Contact.lateral ν.toMeasure i j (box (M * R)) f t x y * f y :=
            Finset.sum_le_sum_of_subset_of_nonneg hB fun y _ _ => mul_nonneg (hn y) (hf.nonneg y)
        _ ≤ _ := (hb.lateral_row f hf.nonneg t ht x).trans (hr x (hB hx))
    have h2 : ∑ y ∈ B, Contact.lateral ν.toMeasure i j (box (M * R)) f t x y ≤ W / c * R ^ 2 := by
      rw [← mul_le_mul_iff_right₀ (show 0 < c / q ^ 5 by positivity)]
      refine h1.trans_eq ?_
      rw [← hq2]
      field_simp
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hn := hb.loss_nonneg f hf.nonneg
    calc _ ≤ ∑ x ∈ B, W ^ 3 / c * R * (f x * loss ν.toMeasure i j (box (M * R)) f x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (hn x)
          calc _ ≤ (W / q) ^ 3 := pow_le_pow_left₀ (hr0 x) (hr x (hB hx)) 3
            _ = W ^ 3 / c * R * (c / q ^ 5) := by rw [← hq2]; field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (hl x hx) (by positivity)
      _ ≤ W ^ 3 / c * R * deficit ν.toMeasure i j (box (M * R)) f := by
          rw [← Finset.mul_sum, ← loss_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hB
            fun x _ _ => mul_nonneg (hf.nonneg x) (hn x)) (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR0.le) ?_
          rw [← loss_sum]
          exact Finset.sum_nonneg fun x _ => mul_nonneg (hf.nonneg x) (hn x)
  · calc _ ≤ ∑ x ∈ B, (W / q) ^ 4 := (hb.touch_le f hf.nonneg B).trans
          (Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (hr0 x) (hr x (hB hx)) 4)
      _ ≤ (2 * M + 1) ^ 3 * R ^ 3 * (W / q) ^ 4 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * M + 1) ^ 3 * W ^ 4 * R := by rw [← hq2]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR0.le
  · exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
