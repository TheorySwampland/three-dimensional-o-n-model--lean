module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Wire
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Fin.Tuple.Basic

/-! Directions on a circle whose products compensate the distances of finitely many points,
nullcone/diagram.md (5), with constants which depend on the number of points. The angles are
chosen one after the other: a new point gets the angle of its nearest neighbour, shifted by
the square root of the distance and kept away from the other angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Function Set

/-- One of `n + 1` separated numbers is far from `n` given ones. -/
theorem exists_far {n : ℕ} (y : Fin n → ℝ) (z r : ℝ) (hr : 0 < r) :
    ∃ t : ℝ, r ≤ t ∧ t ≤ 2 * r ∧ ∀ l, r / (4 * (n + 1)) ≤ |z + t - y l| := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  by_contra! h
  let u (m : Fin (n + 1)) : ℝ := r + m * (r / (n + 1))
  have hu (m : Fin (n + 1)) : r ≤ u m ∧ u m ≤ 2 * r := by
    have h1 : (m : ℝ) ≤ n + 1 := by exact_mod_cast m.is_lt.le
    have h2 : (m : ℝ) * (r / (n + 1)) ≤ r := by
      rw [mul_div_assoc', div_le_iff₀ hn]
      nlinarith
    exact ⟨by simp only [u]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (div_pos hr hn).le],
      by simp only [u]; linarith⟩
  choose φ hφ using fun m => h (u m) (hu m).1 (hu m).2
  obtain ⟨m, m', hm, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
  have h1 := hφ m
  have h2 := hφ m'
  rw [← he] at h2
  have h3 : r / (n + 1) ≤ |u m - u m'| := by
    have h4 : u m - u m' = ((m : ℝ) - m') * (r / (n + 1)) := by simp only [u]; ring
    rw [h4, abs_mul, abs_of_pos (div_pos hr hn)]
    refine le_mul_of_one_le_left (div_pos hr hn).le ?_
    have h5 : ((m : ℕ) : ℤ) - (m' : ℕ) ≠ 0 := fun h' => hm (Fin.ext (by omega))
    have h6 := Int.one_le_abs h5
    exact_mod_cast h6
  have h4 : |u m - u m'| < r / (4 * (n + 1)) + r / (4 * (n + 1)) := by
    calc _ = |(z + u m - y (φ m)) - (z + u m' - y (φ m))| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ < _ := add_lt_add h1 h2
  have h5 : r / (4 * (n + 1)) + r / (4 * (n + 1)) = r / (n + 1) / 2 := by
    field_simp
    ring
  linarith [div_pos hr hn]

/-- Finitely many points and their angles. -/
theorem exists_angle (n : ℕ) : ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ {X : Type} [PseudoMetricSpace X] (p : Fin n → X), (∀ k l, k ≠ l → p k ≠ p l) →
      (∀ k l, k ≠ l → 0 < dist (p k) (p l)) → ∃ θ : Fin n → ℝ, ∀ k l,
        c * √(dist (p k) (p l)) ≤ |θ k - θ l| ∧ |θ k - θ l| ≤ C * √(dist (p k) (p l)) := by
  induction n with
  | zero => exact ⟨1, 1, one_pos, le_rfl, le_rfl, fun p _ _ => ⟨fun _ => 0, fun k => k.elim0⟩⟩
  | succ n ih =>
    obtain ⟨c, C, hc, hc1, hC, ih⟩ := ih
    have hn : (0 : ℝ) < n + 1 := by positivity
    -- the new constants
    set K := 1 + (4 / c) ^ 2 with hK
    have hK1 : 1 ≤ K := by rw [hK]; linarith [sq_nonneg (4 / c)]
    let c' := min (c / 4) (1 / (4 * (n + 1)) / √K)
    have hsK : 0 < √K := Real.sqrt_pos.mpr (by linarith)
    have hc' : 0 < c' := lt_min (by positivity) (by positivity)
    refine ⟨c', 2 + 2 * C, hc', (min_le_left _ _).trans (by linarith), by linarith,
      fun {X} _ p hp hd => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · refine ⟨fun _ => 0, fun k l => ?_⟩
      have : k = l := Subsingleton.elim (α := Fin 1) k l
      subst this
      simp
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    obtain ⟨θ, hθ⟩ := ih (fun k => p k.castSucc) (fun k l h => hp _ _ fun h' =>
      h (Fin.castSucc_injective n h')) fun k l h => hd _ _ fun h' => h (Fin.castSucc_injective n h')
    let q := p (Fin.last n)
    obtain ⟨m, hm⟩ := Finite.exists_min fun k : Fin n => dist q (p k.castSucc)
    set δ := dist q (p m.castSucc) with hδ
    have hδ0 : 0 < δ := hd _ _ (Fin.castSucc_lt_last m).ne'
    have hs : 0 < √δ := Real.sqrt_pos.mpr hδ0
    obtain ⟨t, ht1, ht2, ht⟩ := exists_far θ (θ m) (√δ) hs
    -- the bounds for the new point
    have key (l : Fin n) : c' * √(dist q (p l.castSucc)) ≤ |θ m + t - θ l| ∧
        |θ m + t - θ l| ≤ (2 + 2 * C) * √(dist q (p l.castSucc)) := by
      set D := dist q (p l.castSucc) with hD
      have hDδ : δ ≤ D := hm l
      have hD0 : 0 < D := hδ0.trans_le hDδ
      have hsD : √δ ≤ √D := Real.sqrt_le_sqrt hDδ
      obtain ⟨h1, h2⟩ := hθ m l
      constructor
      · rcases le_total D (K * δ) with h3 | h3
        · refine le_trans ?_ (ht l)
          have h4 : √D ≤ √K * √δ := by
            rw [← Real.sqrt_mul (by linarith)]
            exact Real.sqrt_le_sqrt h3
          calc c' * √D ≤ (1 / (4 * (n + 1)) / √K) * (√K * √δ) :=
                mul_le_mul (min_le_right _ _) h4 (Real.sqrt_nonneg _) (by positivity)
            _ = √δ / (4 * (n + 1)) := by field_simp
        · -- the point is far from `l` compared with its neighbour
          have h4 : D - δ ≤ dist (p m.castSucc) (p l.castSucc) := by
            have := dist_triangle q (p m.castSucc) (p l.castSucc)
            linarith
          have h5 : 4 / c * √δ ≤ √(D - δ) := by
            refine Real.le_sqrt_of_sq_le ?_
            rw [mul_pow, Real.sq_sqrt hδ0.le]
            rw [hK] at h3
            linarith
          have h6 : √D ≤ √(D - δ) + √δ := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hδ0.le]
            linarith [mul_nonneg (Real.sqrt_nonneg (D - δ)) hs.le]
          have h7 : √(D - δ) ≤ √(dist (p m.castSucc) (p l.castSucc)) := Real.sqrt_le_sqrt h4
          have h8 : 4 * √δ ≤ c * √(D - δ) := by
            have := mul_le_mul_of_nonneg_left h5 hc.le
            rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
          have h9 : |θ m - θ l| - t ≤ |θ m + t - θ l| := by
            have := abs_sub_abs_le_abs_sub (θ m - θ l) (-t)
            rw [abs_neg, abs_of_pos (hs.trans_le ht1), sub_neg_eq_add] at this
            rwa [show θ m + t - θ l = θ m - θ l + t by ring]
          have h10 : c' * √D ≤ c / 4 * (√(D - δ) + √δ) :=
            mul_le_mul (min_le_left _ _) h6 (Real.sqrt_nonneg _) (by positivity)
          have h11 : c * √(D - δ) ≤ |θ m - θ l| := (mul_le_mul_of_nonneg_left h7 hc.le).trans h1
          have h12 : c * √δ ≤ √δ := mul_le_of_le_one_left hs.le hc1
          nlinarith
      · have h3 : dist (p m.castSucc) (p l.castSucc) ≤ 2 ^ 2 * D := by
          have h4 := dist_triangle (p m.castSucc) q (p l.castSucc)
          rw [dist_comm (p m.castSucc) q] at h4
          linarith
        have h4 : √(dist (p m.castSucc) (p l.castSucc)) ≤ 2 * √D := by
          refine (Real.sqrt_le_sqrt h3).trans_eq ?_
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        calc |θ m + t - θ l| = |(θ m - θ l) + t| := by congr 1; ring
          _ ≤ |θ m - θ l| + |t| := abs_add_le _ _
          _ ≤ C * (2 * √D) + 2 * √D := by
              refine add_le_add (h2.trans (mul_le_mul_of_nonneg_left h4 (by linarith))) ?_
              rw [abs_of_pos (hs.trans_le ht1)]
              linarith
          _ = _ := by ring
    refine ⟨Fin.snoc θ (θ m + t), fun k l => ?_⟩
    induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => simp
      | cast l =>
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact key l
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Fin.snoc_castSucc, abs_sub_comm, dist_comm]
        exact key k
      | cast l =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        obtain ⟨h1, h2⟩ := hθ k l
        have h3 := Real.sqrt_nonneg (dist (p k.castSucc) (p l.castSucc))
        refine ⟨(mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) h3).trans h1,
          h2.trans (mul_le_mul_of_nonneg_right (by linarith) h3)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
