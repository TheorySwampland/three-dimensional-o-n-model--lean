module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Loop
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Count

/-! A countably additive functional of the counts at the sites which removes
closed walks from every site by the rule of the loop gas is the loop gas -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {V D : Type*} [DecidableEq V] [Fintype V] [Fintype D] {s t : D → V} {f : D → ℝ≥0∞}

omit [Fintype V] in
/-- The number of departures at one site is an additive observable. -/
theorem soup_visit (c : ℝ≥0∞) (x : V) (F : (V → ℕ) → ℝ≥0∞) :
    soup (loopVisits s) (fun l => c * loopWeight s t f l) (fun m => (m x : ℝ≥0∞) * F m) 0 =
      c * ∑' n, soup (loopVisits s) (fun l => c * loopWeight s t f l)
        (walk s t f x (n + 1) x F) 0 := by
  rw [soup_mark (ν := fun m : V → ℕ => (m x : ℝ≥0∞)) fun a b => by simp]
  have h : step (loopVisits s) (fun l => c * loopWeight s t f l * (loopVisits s l x : ℝ≥0∞)) F =
      fun m => c * ∑' n, walk s t f x (n + 1) x F m := by
    funext m
    rw [← step_loop_marked, step, step, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun l => by ring
  rw [h, soup_const_mul, soup_tsum]
  simp

/-- The indicator of one vector of counts. -/
def atom (k m : V → ℕ) : ℝ≥0∞ := if m = k then 1 else 0

omit [DecidableEq V] in
theorem atom_expand (F : (V → ℕ) → ℝ≥0∞) : F = fun m => ∑' k, F k * atom k m := by
  funext m
  rw [tsum_eq_single m fun k hk => by simp [atom, Ne.symm hk]]
  simp [atom]

omit [Fintype V] [Fintype D] in
theorem visits_ne_zero {n : ℕ} (d : Fin (n + 1) → D) : visits s d ≠ 0 := by
  intro h
  have h1 := congrFun h (s (d 0))
  rw [visits, Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_zero_iff] at h1
  simpa [unit] using h1 0 (Finset.mem_univ _)

omit [Fintype D] in
theorem sum_visits {n : ℕ} (d : Fin n → D) : ∑ y, visits s d y = n := by
  simp only [visits, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [unit]

theorem walk_length_support {n : ℕ} {x : V} {k m : V → ℕ}
    (h : walk s t f x (n + 1) x (atom k) m ≠ 0) : ∑ y, m y + (n + 1) = ∑ y, k y := by
  classical
  rw [walk_eq_sum] at h
  obtain ⟨d,-,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hd
  swap
  · exact absurd rfl hd
  have hk : m + visits s d = k := by
    by_contra hk
    exact hd (by simp [atom, hk])
  rw [← hk]
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_visits]

theorem walk_atom_support {n : ℕ} {x : V} {k m : V → ℕ}
    (h : walk s t f x (n + 1) x (atom k) m ≠ 0) : ∑ y, m y < ∑ y, k y := by
  have h1 := walk_length_support h
  omega

/-- The rule for removing closed walks determines the functional. -/
theorem eq_soup (c : ℝ≥0∞) {Λ : ((V → ℕ) → ℝ≥0∞) → ℝ≥0∞} (h0 : Λ (atom 0) = 1)
    (ha : ∀ F, Λ F = ∑' k, F k * Λ (atom k))
    (hr : ∀ (x : V) (k : V → ℕ), (k x : ℝ≥0∞) * Λ (atom k) =
      c * ∑' n, Λ (walk s t f x (n + 1) x (atom k))) (F : (V → ℕ) → ℝ≥0∞) :
    Λ F = soup (loopVisits s) (fun l => c * loopWeight s t f l) F 0 := by
  let Γ (F : (V → ℕ) → ℝ≥0∞) := soup (loopVisits s) (fun l => c * loopWeight s t f l) F 0
  have hΓ (F : (V → ℕ) → ℝ≥0∞) : Γ F = ∑' k, F k * Γ (atom k) := by
    change soup _ _ F 0 = _
    conv_lhs => rw [atom_expand F]
    rw [soup_tsum]
    exact tsum_congr fun k => soup_const_mul _ _
  have hs (N : ℕ) : ∀ k : V → ℕ, ∑ y, k y ≤ N → Λ (atom k) = Γ (atom k) := by
    induction N with
    | zero =>
      intro k hk
      have hk0 : k = 0 := funext fun y =>
        (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hk)) y (Finset.mem_univ _)
      subst hk0
      rw [h0]
      refine (le_antisymm ?_ ?_)
      · exact (by simp [atom] : (1 : ℝ≥0∞) = atom (0 : V → ℕ) 0).trans_le le_soup
      · refine (soup_le_add_step).trans (le_of_eq ?_)
        have hz : step (loopVisits s) (fun l => c * loopWeight s t f l) (atom (0 : V → ℕ)) =
            fun _ => 0 * 1 := by
          funext m
          rw [step, zero_mul]
          refine tsum_eq_zero_iff.mpr fun l => ?_
          have hl : m + loopVisits s l ≠ 0 := fun h =>
            visits_ne_zero (s := s) l.2 (funext fun y => (Nat.add_eq_zero_iff.mp (congrFun h y)).2)
          simp [atom, hl]
        rw [hz, soup_const_mul]
        simp [atom]
    | succ N ih =>
      intro k hk
      by_cases hk0 : k = 0
      · exact ih k (by simp [hk0])
      · obtain ⟨x,hx⟩ := Function.ne_iff.mp hk0
        have hw (n : ℕ) : Λ (walk s t f x (n + 1) x (atom k)) =
            Γ (walk s t f x (n + 1) x (atom k)) := by
          rw [ha, hΓ]
          refine tsum_congr fun m => ?_
          by_cases hm : walk s t f x (n + 1) x (atom k) m = 0
          · rw [hm, zero_mul, zero_mul]
          · rw [ih m (Nat.lt_succ_iff.mp ((walk_atom_support hm).trans_le hk))]
        have h2 : (k x : ℝ≥0∞) * Γ (atom k) = c * ∑' n, Γ (walk s t f x (n + 1) x (atom k)) := by
          rw [← soup_visit]
          have hm : (fun m : V → ℕ => (m x : ℝ≥0∞) * atom k m) = fun m => (k x : ℝ≥0∞) * atom k m := by
            funext m
            by_cases h : m = k
            · rw [h]
            · simp [atom, h]
          rw [hm, soup_const_mul]
        have h3 := (hr x k).trans ((congrArg (c * ·) (tsum_congr hw)).trans h2.symm)
        exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr hx) (ENNReal.natCast_ne_top _)).mp h3
  refine (ha F).trans ((tsum_congr fun k => ?_).trans (hΓ F).symm)
  rw [hs _ k le_rfl]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
