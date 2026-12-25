module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Replace
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Path

/-! Growth of the open paths of an arbitrary source, and the majorant of the partition
functions of the amplitudes. A Gaussian with a large rate is a supersolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory Function
open FixedCenter.Large.Wick Stiffness.Predict
open scoped Topology

theorem ramp_le {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) :
    ρ * ∫ t in (0:ℝ)..ρ, Real.exp (κ * t ^ 2 / 2) ≤ 2 / κ * Real.exp (κ * ρ ^ 2 / 2) := by
  rcases hρ.eq_or_lt with rfl | h0
  · simp only [zero_mul]; positivity
  have hc : 0 < κ * ρ / 2 := by positivity
  have h1 : ∫ t in (0:ℝ)..ρ, Real.exp (κ * t ^ 2 / 2) ≤ ∫ t in (0:ℝ)..ρ, Real.exp (κ * ρ / 2 * t) := by
    refine intervalIntegral.integral_mono_on hρ (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (κ * t ^ 2 / 2)).continuousOn.intervalIntegrable
        (by fun_prop : Continuous fun t : ℝ => Real.exp (κ * ρ / 2 * t)).continuousOn.intervalIntegrable
          fun t ht => Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 ht.1) hκ.le
    linarith [sq t]
  have h2 : ∫ t in (0:ℝ)..ρ, Real.exp (κ * ρ / 2 * t) = (κ * ρ / 2)⁻¹ * (Real.exp (κ * ρ / 2 * ρ) - 1) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hc.ne', integral_exp]
    simp
  rw [h2] at h1
  calc _ ≤ ρ * ((κ * ρ / 2)⁻¹ * (Real.exp (κ * ρ / 2 * ρ) - 1)) := mul_le_mul_of_nonneg_left h1 hρ
    _ = 2 / κ * (Real.exp (κ * ρ ^ 2 / 2) - 1) := by
        rw [show κ * ρ / 2 * ρ = κ * ρ ^ 2 / 2 by ring]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {g : V → (V → ℝ) → ℝ}

theorem bell_update (κ : ℝ) (r : V → ℝ) (i : V) (t : ℝ) :
    bell (fun _ => κ) (update r i t) =
      Real.exp (∑ x ∈ Finset.univ.erase i, κ * r x ^ 2 / 2) * Real.exp (κ * t ^ 2 / 2) := by
  rw [bell, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, Real.exp_add, mul_comm]
  congr 2
  exact Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]

theorem sweep_bell {F : (V → ℝ) → ℝ} {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (h : ∀ r, |F r| ≤ B * bell (fun _ => κ) r) (i : V) (r : V → ℝ) :
    |sweep i F r| ≤ 2 * B / κ * bell (fun _ => κ) r := by
  set E := Real.exp (∑ x ∈ Finset.univ.erase i, κ * r x ^ 2 / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hcont : Continuous fun t : ℝ => B * E * Real.exp (κ * t ^ 2 / 2) := by fun_prop
  have h1 : |∫ t in (0:ℝ)..r i, F (update r i t)| ≤
      |∫ t in (0:ℝ)..r i, B * E * Real.exp (κ * t ^ 2 / 2)| := by
    have hb (t : ℝ) : ‖F (update r i t)‖ ≤ B * E * Real.exp (κ * t ^ 2 / 2) := by
      rw [Real.norm_eq_abs, mul_assoc, hE, ← bell_update]
      exact h _
    exact intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume)
      (f := fun t => F (update r i t)) (.of_forall hb) (hcont.intervalIntegrable _ _)
  have h2 : |∫ t in (0:ℝ)..r i, B * E * Real.exp (κ * t ^ 2 / 2)| =
      B * E * ∫ t in (0:ℝ)..|r i|, Real.exp (κ * t ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B * E)]
    congr 1
    rcases le_total 0 (r i) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (intervalIntegral.integral_nonneg h0 fun t _ =>
        (Real.exp_pos _).le)]
    · have h3 : ∫ t in (0:ℝ)..r i, Real.exp (κ * t ^ 2 / 2) =
          -∫ t in (0:ℝ)..-r i, Real.exp (κ * t ^ 2 / 2) := by
        have := intervalIntegral.integral_comp_neg (a := 0) (b := r i)
          (fun t : ℝ => Real.exp (κ * t ^ 2 / 2))
        simp only [neg_sq, neg_zero] at this
        rw [this, intervalIntegral.integral_symm]
      rw [h3, abs_neg, abs_of_nonpos h0, abs_of_nonneg (intervalIntegral.integral_nonneg
        (neg_nonneg.mpr h0) fun t _ => (Real.exp_pos _).le)]
  rw [sweep, abs_mul]
  calc _ ≤ |r i| * (B * E * ∫ t in (0:ℝ)..|r i|, Real.exp (κ * t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans_eq h2) (abs_nonneg _)
    _ = B * E * (|r i| * ∫ t in (0:ℝ)..|r i|, Real.exp (κ * t ^ 2 / 2)) := by ring
    _ ≤ B * E * (2 / κ * Real.exp (κ * |r i| ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (ramp_le hκ (abs_nonneg _)) (by positivity)
    _ = _ := by
        rw [sq_abs]
        have h4 := bell_update κ r i (r i)
        rw [update_eq_self] at h4
        rw [h4]
        ring

theorem walk_bell (hJ0 : ∀ x y, 0 ≤ J x y) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hr : ∀ i, 4 * rate J i ≤ κ) (h : ∀ i r, |g i r| ≤ B * bell (fun _ => κ) r) (n : ℕ) :
    ∀ (i : V) (r : V → ℝ), |walk J g n i r| ≤ 2 * (B * (1 / 2) ^ n) / κ * bell (fun _ => κ) r := by
  induction n with
  | zero => exact fun i r => sweep_bell hκ (by positivity) (by simpa using h i) i r
  | succ n ih =>
    refine fun i r => sweep_bell (F := fun r => ∑ x, J i x * walk J g n x r)
      (B := B * (1 / 2) ^ (n + 1)) hκ (by positivity) (fun r => ?_) i r
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ x, J i x * (2 * (B * (1 / 2) ^ n) / κ * bell (fun _ => κ) r) :=
          Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg (hJ0 i x)]
            exact mul_le_mul_of_nonneg_left (ih x r) (hJ0 i x)
      _ = rate J i * (2 * (B * (1 / 2) ^ n) / κ * bell (fun _ => κ) r) := by
          rw [← Finset.sum_mul, rate]
      _ ≤ κ / 4 * (2 * (B * (1 / 2) ^ n) / κ * bell (fun _ => κ) r) :=
          mul_le_mul_of_nonneg_right (by linarith [hr i])
            (mul_nonneg (by positivity) (bell_pos _ r).le)
      _ = _ := by rw [pow_succ]; field_simp; ring

/-- Open paths keep a Gaussian growth of large rate. -/
theorem path_tame (hJ0 : ∀ x y, 0 ≤ J x y) {l : ℝ} (hl : 0 < l) (hr : ∀ i, 4 * rate J i ≤ l)
    (hg : ∀ i, Tame (fun _ => l) (g i)) (i : V) : Tame (fun _ => l) (path J g i) := by
  refine ⟨continuous_path (fun i => (hg i).1) i, fun ε hε => ?_⟩
  choose C hC hC' using fun i => (hg i).2 ε hε
  have hκ : 0 < l + ε := by linarith
  have hB : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  have hw := walk_bell (g := g) hJ0 hκ hB (fun i => (hr i).trans (by linarith)) fun i r =>
    (hC' i r).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC i)
      (Finset.mem_univ i)) (bell_pos _ r).le)
  refine ⟨4 * (∑ i, C i) / (l + ε), by positivity, fun r => ?_⟩
  have hs : HasSum (fun n : ℕ => 2 * ((∑ i, C i) * (1 / 2) ^ n) / (l + ε) *
      bell (fun _ => l + ε) r) (4 * (∑ i, C i) / (l + ε) * bell (fun _ => l + ε) r) := by
    have h1 := (hasSum_geometric_two.mul_left (2 * (∑ i, C i) / (l + ε))).mul_right
      (bell (fun _ => l + ε) r)
    convert h1 using 1
    · funext n; ring
    · ring
  change ‖∑' n, walk J g n i r‖ ≤ _
  exact tsum_of_norm_bounded hs fun n => hw n i r

omit [DecidableEq V] in
/-- The partition function in a field is dominated by the product majorant. -/
theorem vacuum_le_major {h : V → SpinSpace N} (hJ : ∀ x y, J x y = J y x)
    (hJ0 : ∀ x y, 0 ≤ J x y) {l : ℝ} (hr : ∀ i, rate J i + 1 ≤ l) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r, vacuum J h r ≤ c * major N l r := by
  refine ⟨Real.exp (∑ x, ‖h x‖ ^ 2 / 2), (Real.exp_pos _).le, fun r => ?_⟩
  have hb (σ : V → Spin N) : (1:ℝ) * Real.exp (action J h (joined (r, σ))) ≤
      Real.exp (∑ x, ‖h x‖ ^ 2 / 2) * bell (fun _ => l) r := by
    rw [one_mul, bell, ← Real.exp_add, ← Finset.sum_add_distrib]
    refine Real.exp_le_exp.mpr ((action_le hJ0 r σ).trans ?_)
    refine (add_le_add_left (energy_le hJ hJ0 _) _).trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := two_mul_le_add_sq ‖h x‖ |r x|
    have h2 := mul_le_mul_of_nonneg_right (hr x) (sq_nonneg (r x))
    rw [sq_abs] at h1 ⊢
    linarith
  have ht : total J h (fun _ => 1) r ≤ Real.exp (∑ x, ‖h x‖ ^ 2 / 2) * bell (fun _ => l) r := by
    calc _ ≤ ∫ _σ : V → Spin N, Real.exp (∑ x, ‖h x‖ ^ 2 / 2) * bell (fun _ => l) r
          ∂LeeYang.prior V N :=
          integral_mono (integrable_total continuous_const r) (integrable_const _) hb
      _ = _ := by simp
  calc _ = radius N r * total J h (fun _ => 1) r := rfl
    _ ≤ radius N r * (Real.exp (∑ x, ‖h x‖ ^ 2 / 2) * bell (fun _ => l) r) :=
        mul_le_mul_of_nonneg_left ht (radius_nonneg r)
    _ = _ := by rw [major]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
