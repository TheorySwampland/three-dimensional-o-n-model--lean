module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Rule

/-! Gases of undirected edges with an even degree at every site. With the moments of
one real coordinate at each site they are gases of loops with half the weight -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {V K : Type*} [DecidableEq V] [Fintype V] {u v : K → V} {A : K → ℝ≥0∞}

/-- The numerators of the even moments of one coordinate. -/
def half : ℕ → ℝ≥0∞
  | 0 => 1
  | n + 1 => ((n : ℝ≥0∞) + 2⁻¹) * half n

theorem half_pos (n : ℕ) : half n ≠ 0 := by
  induction n with
  | zero => simp [half]
  | succ n ih => simp [half, ih]

theorem half_ne_top (n : ℕ) : half n ≠ ∞ := by
  induction n with
  | zero => simp [half]
  | succ n ih => exact ENNReal.mul_ne_top (by simp) ih

/-- The moments of one real coordinate at every site. -/
def halves (m : V → ℕ) : ℝ≥0∞ := ∏ x, half (m x)

omit [DecidableEq V] in
theorem halves_zero : halves (0 : V → ℕ) = 1 := by simp [halves, half]

theorem halves_unit (m : V → ℕ) (x : V) :
    halves (m + unit x) = ((m x : ℝ≥0∞) + 2⁻¹) * halves m := by
  rw [halves, halves, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ (fun y => half (m y)) (Finset.mem_univ x), ← mul_assoc]
  congr 1
  · simp [unit, half]
  · refine Finset.prod_congr rfl fun y hy => ?_
    simp [unit, (Finset.mem_erase.mp hy).1]

/-- The two orientations of an edge. -/
def source (u v : K → V) (d : K × Bool) : V := if d.2 then u d.1 else v d.1

/-- The endpoint after the edge. -/
def target (u v : K → V) (d : K × Bool) : V := if d.2 then v d.1 else u d.1

/-- The degrees of one edge. -/
def edgeCount (u v : K → V) (k : K) : V → ℕ := unit (u k) + unit (v k)

/-- The readings of the configurations with even degrees. -/
def even (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) : ℝ≥0∞ :=
  ∑' q : V → ℕ, if m = q + q then halves q * F q else 0

/-- The configurations with an open strand from `x` to `y`. -/
def open' (x y : V) (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) : ℝ≥0∞ :=
  ∑' q : V → ℕ, if m + unit y = q + q + unit x then halves (q + unit x) * F q else 0

/-- Take a departure from `y` out of the configurations. -/
def loosen (x y : V) (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) : ℝ≥0∞ :=
  ∑' q : V → ℕ, if m + unit y = q + q + unit x then halves (q - unit y + unit x) * F q else 0

omit [Fintype V] in
/-- Move a sum over the counts by one visit. -/
theorem tsum_unit {P : (V → ℕ) → Prop} [DecidablePred P] (g : (V → ℕ) → ℝ≥0∞) (y : V)
    (h : ∀ q, P q → q y ≠ 0) :
    (∑' q, if P q then g q else 0) = ∑' q, if P (q + unit y) then g (q + unit y) else 0 := by
  have hi : Function.Injective fun q : V → ℕ => q + unit y := add_left_injective _
  refine (hi.tsum_eq (f := fun q => if P q then g q else 0) fun q hq => ?_).symm
  have hP : P q := by
    by_contra hc
    exact hq (ite_eq_right hc)
  refine ⟨q - unit y,funext fun z => ?_⟩
  by_cases hz : z = y
  · subst hz
    simpa [unit] using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (h q hP))
  · simp [unit, hz]

theorem even_shift (x z : V) (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) :
    even F (m + unit x + unit z) = open' x z (fun m => F (m + unit x)) m := by
  rw [even, open', tsum_unit _ x fun q hq h0 => ?_]
  · refine tsum_congr fun q => ?_
    have hc : m + unit x + unit z = q + unit x + (q + unit x) ↔
        m + unit z = q + q + unit x := by
      rw [add_right_comm, ← add_assoc, add_left_inj, add_right_comm q]
    simp only [hc]
  · have := congrFun hq x
    simp [unit, h0] at this

theorem loosen_shift (x y z : V) (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) :
    loosen x y F (m + unit y + unit z) = open' x z (fun m => F (m + unit y)) m := by
  rw [loosen, open', tsum_unit _ y fun q hq h0 => ?_]
  · refine tsum_congr fun q => ?_
    have hc : m + unit y + unit z + unit y = q + unit y + (q + unit y) + unit x ↔
        m + unit z = q + q + unit x := by
      constructor
      · intro h
        funext w
        have := congrFun h w
        simp only [Pi.add_apply] at this ⊢
        omega
      · intro h
        funext w
        have := congrFun h w
        simp only [Pi.add_apply] at this ⊢
        omega
    have hs : q + unit y - unit y = q := funext fun z => Nat.add_sub_cancel _ _
    simp only [hc, hs]
  · have := congrFun hq y
    by_cases hx : x = y
    · subst hx
      simp [unit, h0] at this
    · simp [unit, h0, Ne.symm hx] at this

theorem open_split (x y : V) (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) :
    open' x y F m = (if y = x then 2⁻¹ * even F m else 0) +
      2⁻¹ * ((m y : ℝ≥0∞) * loosen x y F m) := by
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  by_cases hy : y = x
  · subst hy
    simp only [ite_true, open', even, loosen, ← ENNReal.tsum_mul_left]
    rw [← tsum_add]
    refine tsum_congr fun q => ?_
    simp only [add_left_inj]
    split_ifs with h
    · have hm : (m y : ℝ≥0∞) = 2 * (q y : ℝ≥0∞) := by
        rw [h]
        push_cast [Pi.add_apply]
        ring
      rw [halves_unit, hm, ← mul_assoc, ← mul_assoc, ← mul_assoc (2⁻¹ : ℝ≥0∞) 2, h2, one_mul]
      by_cases h0 : q y = 0
      · simp [h0, mul_assoc]
      · have h1 : q - unit y + unit y = q := by
          funext z
          by_cases hz : z = y
          · subst hz
            simpa [unit] using Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          · simp [unit, hz]
        rw [h1]
        ring
    · simp
  · simp only [hy, ite_false, zero_add, open', loosen, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    split_ifs with h
    · have h0 : m y + 1 = q y + q y := by
        have := congrFun h y
        simpa [unit, hy] using this
      obtain ⟨n,hn⟩ : ∃ n, q y = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have h1 : q - unit y + unit x + unit y = q + unit x := by
        funext z
        by_cases hz : z = y
        · subst hz
          simp [unit, hy, hn]
        · simp [unit, hz]
      have h3 : (q - unit y + unit x) y = n := by simp [unit, hy, hn]
      have h4 : (m y : ℝ≥0∞) = 2 * n + 1 := by
        have : m y = 2 * n + 1 := by omega
        rw [this]
        push_cast
        rfl
      rw [← h1, halves_unit, h3, h4, ← mul_assoc, ← mul_assoc, mul_add, ← mul_assoc, h2, one_mul,
        mul_one]
    · simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
