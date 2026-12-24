module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Sphere
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Weight

/-! The marked paths of a one-component spin give the table of split pairs. The
only remaining input is the positivity of `m mᵀ - M` in
uniform-phase-diagram/center/sign.md, (3), for nonnegative amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Finset MeasureTheory Function

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a : Fin N}
  {J : I → I → ℝ}

/-- The second inequality of center/sign.md, (3), for the marked paths. -/
def Gram (J : I → I → ℝ) : Prop :=
  ∀ c r v : I → ℝ, (∀ i, 0 < c i) → (∀ i, 0 ≤ r i) →
    ∑ i, ∑ j, v i * v j * Wick.split J c r i j ≤ (∑ i, v i * Wick.magnet J c r i) ^ 2

theorem average_eq (J : I → I → ℝ) (f : (I → ℝ) → ℝ) (r : I → ℝ) :
    Wick.average J f r = spread (fun y => f y * Real.exp (energy J y)) r := by
  have h : (Fintype.card (I → ℤˣ) : ℝ) = 2 ^ Fintype.card I := by
    have hu : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, hu]
    push_cast
    rfl
  rw [Wick.average, spread, h, div_eq_inv_mul]
  rfl

theorem partition_eq (J : I → I → ℝ) (r : I → ℝ) : Wick.partition J r = mass J r := by
  rw [Wick.partition, average_eq, mass]
  simp only [one_mul]

theorem pair_eq (J : I → I → ℝ) (i j : I) (r : I → ℝ) : Wick.pair J i j r = second J i j r := by
  rw [Wick.pair, average_eq, second]
  simp only [mul_assoc]

omit [Fintype I] in
/-- Changes of the signs of the amplitudes. -/
theorem sweep_switch (ε : I → ℤˣ) (i : I) (f : (I → ℝ) → ℝ) (r : I → ℝ) :
    Wick.sweep i f (switch ε r) = Wick.sweep i (fun r => f (switch ε r)) r := by
  have h1 (t : ℝ) : switch ε (update r i t) = update (switch ε r) i (unit (ε i) * t) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [switch]
    · simp [switch, hj]
  simp only [Wick.sweep, h1]
  change unit (ε i) * r i * ∫ t in (0:ℝ)..unit (ε i) * r i, f (update (switch ε r) i t) = _
  rcases unit_eq (ε i) with h | h
  · simp only [h, one_mul]
  · have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := r i)
      fun t => f (update (switch ε r) i t)
    simp only [h, neg_one_mul]
    rw [h2, neg_zero, intervalIntegral.integral_symm 0 (-r i)]
    ring

theorem spread_switch (F : (I → ℝ) → ℝ) (ε : I → ℤˣ) (r : I → ℝ) :
    spread F (switch ε r) = spread F r := by
  simp only [spread]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight ε) _ _ fun δ => congrArg F (funext fun i => ?_)
  simp [switch, mul_assoc]

theorem four_switch (ε : I → ℤˣ) (i k j l : I) (r : I → ℝ) :
    Wick.four J i k j l (switch ε r) = Wick.four J i k j l r := by
  have hp (r : I → ℝ) : Wick.pair J j l (switch ε r) = Wick.pair J j l r := by
    rw [pair_eq, pair_eq, second, spread_switch]
    rfl
  have h := Wick.path_unique (J := J) (Wick.continuous_source (Wick.continuous_pair (J := J) j l) k)
    (f := fun i r => Wick.four J i k j l (switch ε r))
    (fun i => (Wick.continuous_four i k j l).comp (continuous_switch ε)) (fun i => ?_) i
  · exact congrFun h r
  · funext r
    rw [Wick.four_eq i k j l, sweep_switch]
    simp only [hp, Wick.source_apply]

/-- The signs of the amplitudes. -/
def sign (r : I → ℝ) (i : I) : ℤˣ := if 0 ≤ r i then 1 else -1

omit [Fintype I] [DecidableEq I] in
theorem switch_sign (r : I → ℝ) (i : I) : 0 ≤ switch (sign r) r i := by
  rw [switch, sign]
  split_ifs with h
  · simpa using h
  · have h1 : unit (-1) = -1 := by simp [unit]
    rw [h1, neg_one_mul]
    exact (neg_pos.mpr (not_le.mp h)).le

/-- The table given by the marked paths. -/
def tableOf (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j) (hG : Gram J) (c : I → ℝ)
    (hc : ∀ i, 0 < c i) : Table J c where
  entry i j r := ∑ k, ∑ l, c k * c l * Wick.four J i k j l r
  continuous_entry i j := continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
    continuous_const.mul (Wick.continuous_four i k j l)
  equation i j r _ := by
    let g (k l : I) (r : I → ℝ) : ℝ := (if i = k then Wick.pair J j l r else 0) +
      ∑ x, J i x * Wick.four J x k j l r
    have hg (k l : I) : Continuous (g k l) := by
      refine Continuous.add ?_ (continuous_finsetSum _ fun x _ =>
        continuous_const.mul (Wick.continuous_four x k j l))
      split_ifs
      exacts [Wick.continuous_pair j l, continuous_const]
    have h1 (k l : I) : Wick.four J i k j l r = Wick.sweep i (g k l) r :=
      congrFun (Wick.four_eq i k j l) r
    have h2 (y : I → ℝ) : ∑ m, J i m * ∑ k, ∑ l, c k * c l * Wick.four J m k j l y +
        c i * first J c j y = ∑ k, ∑ l, c k * c l * g k l y := by
      have e1 : ∑ k, ∑ l, c k * c l * (if i = k then Wick.pair J j l y else 0) =
          c i * first J c j y := by
        rw [sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (fun h => (h (mem_univ i)).elim),
          first, mul_sum]
        exact sum_congr rfl fun l _ => by rw [ite_eq_left rfl, pair_eq, mul_assoc]
      have e2 : ∑ m, J i m * ∑ k, ∑ l, c k * c l * Wick.four J m k j l y =
          ∑ k, ∑ l, c k * c l * ∑ m, J i m * Wick.four J m k j l y := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
      rw [← e1, e2]
      simp only [g, mul_add, sum_add_distrib]
      ring
    simp only [h1, h2]
    have h3 (k l : I) : Continuous fun y => c k * c l * g k l y := continuous_const.mul (hg k l)
    have h4 : Wick.sweep i (fun y => ∑ k, ∑ l, c k * c l * g k l y) r =
        ∑ k, ∑ l, c k * c l * Wick.sweep i (g k l) r := by
      rw [Wick.sweep_sum i univ fun k => continuous_finsetSum _ fun l _ => h3 k l]
      refine sum_congr rfl fun k _ => ?_
      rw [Wick.sweep_sum i univ (h3 k)]
      exact sum_congr rfl fun l _ => congrFun (Wick.sweep_const_mul i _ _) r
    exact h4.symm
  symm i j r _ := by
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by
      rw [Wick.four_swap hJ i k j l, mul_comm (c k)]
  nonneg i j r _ := sum_nonneg fun k _ => sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (hc k).le (hc l).le) (Wick.four_nonneg hJ hJ0 i k j l r)
  gram r v _ := by
    let q := switch (sign r) r
    have hm : 0 < mass J r := mass_pos r
    have hmq : mass J q = mass J r := spread_switch _ _ _
    have h1 := hG c q v hc (switch_sign r)
    have h2 (i j : I) : Wick.split J c q i j =
        (∑ k, ∑ l, c k * c l * Wick.four J i k j l r) / mass J r := by
      simp only [Wick.split, Wick.cross, sum_div, partition_eq, hmq, mul_div_assoc]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
        rw [four_switch]
    have h3 (i : I) : Wick.magnet J c q i = first J c i r / mass J r := by
      simp only [Wick.magnet, Wick.kernel, first, sum_div, partition_eq, hmq, mul_div_assoc]
      exact sum_congr rfl fun k _ => by
        rw [pair_eq, second, spread_switch]
        rfl
    simp only [h2, h3, ← mul_div_assoc, ← sum_div] at h1
    rw [div_pow, div_le_div_iff₀ hm (pow_pos hm 2)] at h1
    refine le_of_mul_le_mul_right ?_ hm
    refine le_trans (le_of_eq ?_) h1
    ring

theorem tabled_of_gram (M : Model I E a) (h : Gram M.table) : Tabled M := fun c hc =>
  ⟨tableOf M.table_symm M.table_nonneg h c hc⟩

/-- Equation (1) of center/sign.md from the positivity in (3). -/
theorem pairBound_of_gram (hN : 2 ≤ N.val) (M : Model I E a) (h : Gram M.table) : PairBound M :=
  pairBound hN M (tabled_of_gram M h)

/-- Equation (2) of center/sign.md from the positivity in (3). -/
theorem sphereBound_of_gram (hN : 2 ≤ N.val) (M : Model I E a) (h : Gram M.table) :
    SphereBound M := sphereBound hN M (tabled_of_gram M h)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
