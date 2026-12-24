module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Soup

/-! Elementary identities for the gas of letters: an additive observable marks
one letter, a multiplicative one changes the weights, and only the reachable
points matter -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {L A : Type*} [AddCommMonoid A] {μ : L → A} {ρ σ : L → ℝ≥0∞} {F G : A → ℝ≥0∞} {m : A}

theorem step_iterate_mark {ν : A → ℝ≥0∞} (hν : ∀ a b, ν (a + b) = ν a + ν b) (n : ℕ) :
    (step μ ρ)^[n + 1] (fun m => ν m * F m) m = ν m * (step μ ρ)^[n + 1] F m +
      (n + 1 : ℕ) * (step μ ρ)^[n] (step μ (fun l => ρ l * ν (μ l)) F) m := by
  have hs (H : A → ℝ≥0∞) (m : A) : step μ ρ (fun m => ν m * H m) m =
      ν m * step μ ρ H m + step μ (fun l => ρ l * ν (μ l)) H m := by
    simp only [step, hν, ← ENNReal.tsum_mul_left]
    rw [← tsum_add]
    exact tsum_congr fun l => by ring
  induction n generalizing m with
  | zero => simpa using hs F m
  | succ n ih =>
    have h : (step μ ρ)^[n + 1] (fun m => ν m * F m) = (fun m => ν m * (step μ ρ)^[n + 1] F m) +
        fun m => ((n + 1 : ℕ) : ℝ≥0∞) *
          (step μ ρ)^[n] (step μ (fun l => ρ l * ν (μ l)) F) m := funext fun m => ih
    have hc (n : ℕ) (H : A → ℝ≥0∞) : step μ (fun l => ρ l * ν (μ l)) ((step μ ρ)^[n] H) =
        (step μ ρ)^[n] (step μ (fun l => ρ l * ν (μ l)) H) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', step_comm, ih, Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply', h, step_add, Pi.add_apply, hs, step_const_mul, hc,
      ← Function.iterate_succ_apply' (step μ ρ) (n + 1) F,
      ← Function.iterate_succ_apply' (step μ ρ) n]
    push_cast
    ring

/-- An additive observable marks one letter of the gas. -/
theorem soup_mark {ν : A → ℝ≥0∞} (hν : ∀ a b, ν (a + b) = ν a + ν b) :
    soup μ ρ (fun m => ν m * F m) m =
      ν m * soup μ ρ F m + soup μ ρ (step μ (fun l => ρ l * ν (μ l)) F) m := by
  have hz (H : A → ℝ≥0∞) : soup μ ρ H m =
      H m + ∑' n : ℕ, ((n + 1).factorial : ℝ≥0∞)⁻¹ * (step μ ρ)^[n + 1] H m := by
    rw [soup, tsum_eq_zero_add' CompleteLattice.summable]
    simp
  have hf (n : ℕ) : ((n + 1).factorial : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) =
      (n.factorial : ℝ≥0∞)⁻¹ := by
    have h0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    have h1 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (.inl h0) (.inl h1), mul_right_comm,
      ENNReal.inv_mul_cancel h0 h1, one_mul]
  rw [hz, hz F, mul_add, ← ENNReal.tsum_mul_left, add_assoc, soup, ← tsum_add]
  congr 1
  refine tsum_congr fun n => ?_
  rw [step_iterate_mark hν, mul_add, ← mul_assoc, ← mul_assoc _ (((n + 1 : ℕ) : ℝ≥0∞)), hf,
    mul_left_comm (ν m), mul_assoc]

/-- A multiplicative observable changes the weights. -/
theorem soup_tilt {g : A → ℝ≥0∞} (hg : ∀ a b, g (a + b) = g a * g b) :
    soup μ ρ (fun m => g m * F m) m = g m * soup μ (fun l => ρ l * g (μ l)) F m := by
  have hs (H : A → ℝ≥0∞) : step μ ρ (fun m => g m * H m) =
      fun m => g m * step μ (fun l => ρ l * g (μ l)) H m := by
    funext m
    simp only [step, hg, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun l => by ring
  have hi (n : ℕ) : (step μ ρ)^[n] (fun m => g m * F m) =
      fun m => g m * (step μ (fun l => ρ l * g (μ l)))^[n] F m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hs, Function.iterate_succ_apply']
  simp only [soup, hi, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => mul_left_comm _ _ _

/-- The gas without observable is an exponential series. -/
theorem soup_one : soup μ ρ (fun _ => 1) m =
    ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ * (∑' l, ρ l) ^ n := by
  have hi (n : ℕ) : (step μ ρ)^[n] (fun _ => 1) = fun _ => (∑' l, ρ l) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext m
      simp only [step, ENNReal.tsum_mul_right, pow_succ']
  simp only [soup, hi]

/-- Omitting the letters which leave the support of the observable. -/
theorem soup_congr_support {Q : A → Prop} (hF : ∀ m, Q m → F m = 0)
    (hQ : ∀ m l, Q m → Q (m + μ l)) (h : ∀ l, ρ l = σ l ∨ ∀ m, Q (m + μ l)) :
    soup μ ρ F = soup μ σ F := by
  have hi (n : ℕ) : (step μ ρ)^[n] F = (step μ σ)^[n] F ∧
      ∀ m, Q m → (step μ ρ)^[n] F m = 0 := by
    induction n with
    | zero => exact ⟨rfl,hF⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨?_,fun m hm => ?_⟩
      · rw [← ih.1]
        refine funext fun m => tsum_congr fun l => ?_
        rcases h l with h | h
        · rw [h]
        · rw [ih.2 _ (h m), mul_zero, mul_zero]
      · simp only [step, ih.2 _ (hQ m _ hm), mul_zero, tsum_zero]
  exact funext fun m => tsum_congr fun n => by rw [(hi n).1]

/-- Two observables which agree on the reachable points. -/
theorem soup_congr_reach {P : A → Prop} (hm : P m) (hP : ∀ m l, ρ l ≠ 0 → P m → P (m + μ l))
    (h : ∀ m, P m → F m = G m) : soup μ ρ F m = soup μ ρ G m := by
  have hi (n : ℕ) : ∀ m, P m → (step μ ρ)^[n] F m = (step μ ρ)^[n] G m := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro m hm
      simp only [Function.iterate_succ_apply']
      refine tsum_congr fun l => ?_
      by_cases hl : ρ l = 0
      · rw [hl, zero_mul, zero_mul]
      · rw [ih _ (hP m l hl hm)]
  exact tsum_congr fun n => by rw [hi n m hm]

/-- One letter is taken out of every nonempty sequence. -/
theorem soup_le_add_step : soup μ ρ F m ≤ F m + soup μ ρ (step μ ρ F) m := by
  rw [soup, tsum_eq_zero_add' CompleteLattice.summable]
  refine add_le_add (by simp) (tsum_le_tsum fun n => ?_)
  rw [Function.iterate_succ_apply]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr
    (Nat.cast_le.mpr (Nat.factorial_le n.le_succ))) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
