module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The records of `2 ^ (ρ * n) * b (2 ^ n)` on dyadic scales, from the end of
non-gaussianity/twoplane/current.md: for `ρ > 2` they have lower density at
least `(ρ - 2) / ρ`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current

open Filter

/-- The dyadic index `n` is a record of `2 ^ (ρ * n) * b (2 ^ n)`. -/
def Record (b : ℕ → ℝ) (ρ : ℝ) (n : ℕ) : Prop :=
  ∀ l ≤ n, (2:ℝ)^(ρ*l) * b (2^l) ≤ (2:ℝ)^(ρ*n) * b (2^n)

open Classical in
/-- The number of records in `[0, n]`. -/
def count (b : ℕ → ℝ) (ρ : ℝ) (n : ℕ) : ℕ := ((Finset.range (n+1)).filter (Record b ρ)).card

variable {b : ℕ → ℝ} {ρ : ℝ}

/-- A record on the dyadic scales is a record on all scales, for every exponent. -/
theorem wide_nonneg (hbm : ∀ m n : ℕ, 1 ≤ m → m ≤ n → b n ≤ b m) (hb : ∀ n, 0 ≤ b n) (hρ : 0 ≤ ρ)
    {n : ℕ} (h : Record b ρ n) : IsRecord b ρ ((2:ℝ)^ρ) (2^n) := by
  intro l hl hln
  have hm := Nat.pow_log_le_self 2 (by omega : l ≠ 0)
  have hm' : (l:ℝ) ≤ 2 * 2^(Nat.log 2 l) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) l
    rw [pow_succ] at this
    exact_mod_cast (by omega : l ≤ 2 * 2^(Nat.log 2 l))
  have hmn : Nat.log 2 l ≤ n := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hm.trans hln)
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  set m := Nat.log 2 l
  have h1 := h m hmn
  have e : ∀ k : ℕ, (2:ℝ)^(ρ*k) = ((2:ℝ)^k)^ρ := fun k => by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [e, e] at h1
  have hp : (0:ℝ) < ((2:ℝ)^m)^ρ := by positivity
  calc b l ≤ b (2^m) := hbm _ _ Nat.one_le_two_pow hm
    _ ≤ ((2:ℝ)^n)^ρ * b (2^n) / ((2:ℝ)^m)^ρ := by rw [le_div_iff₀ hp]; linarith
    _ = ((2:ℝ)^n / 2^m)^ρ * b (2^n) := by
      rw [Real.div_rpow (by positivity) (by positivity)]; ring
    _ ≤ (2 * ((2:ℝ)^n / l))^ρ * b (2^n) := by
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) (hb _)
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hl0]
      have : (0:ℝ) < 2^n := by positivity
      nlinarith
    _ = (2:ℝ)^ρ * (((2^n : ℕ) : ℝ) / l)^ρ * b (2^n) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]; push_cast; rfl

/-- A record on the dyadic scales is a record on all scales. -/
theorem wide (hbm : ∀ m n : ℕ, 1 ≤ m → m ≤ n → b n ≤ b m) (hb : ∀ n, 0 ≤ b n) (hρ : 2 < ρ)
    {n : ℕ} (h : Record b ρ n) : IsRecord b ρ ((2:ℝ)^ρ) (2^n) :=
  wide_nonneg hbm hb (by linarith) h

/-- The running maximum grows only at records, by at most `2 ^ ρ` each. -/
theorem le_count (hbm : ∀ m n : ℕ, 1 ≤ m → m ≤ n → b n ≤ b m) (hb : ∀ n, 0 ≤ b n) (hρ : 2 < ρ)
    (n : ℕ) : ∀ m ≤ n, (2:ℝ)^(ρ*m) * b (2^m) ≤ (2:ℝ)^(ρ * count b ρ n) * b 1 := by
  classical
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    have : (1:ℝ) ≤ (2:ℝ)^(ρ * count b ρ 0) := Real.one_le_rpow (by norm_num) (by positivity)
    simpa using le_mul_of_one_le_left (hb 1) this
  | succ n ih =>
    have hc : count b ρ (n+1) = count b ρ n + if Record b ρ (n+1) then 1 else 0 := by
      rw [count, count, Finset.range_add_one (n := n+1), Finset.filter_insert]
      split_ifs with hr
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hmono : (2:ℝ)^(ρ * count b ρ n) * b 1 ≤ (2:ℝ)^(ρ * count b ρ (n+1)) * b 1 := by
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (hb 1)
      have : count b ρ n ≤ count b ρ (n+1) := by omega
      gcongr
    intro m hm
    rcases Nat.lt_or_ge n m with h1 | h1
    · obtain rfl : m = n+1 := by omega
      by_cases hr : Record b ρ (n+1)
      · rw [ite_eq_left hr] at hc
        rw [hc]
        push_cast
        rw [mul_add, mul_add, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), mul_one]
        have h2 := ih n le_rfl
        have h3 := hbm (2^n) (2^(n+1)) Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h4 : (0:ℝ) < (2:ℝ)^ρ := by positivity
        calc (2:ℝ)^(ρ*n) * (2:ℝ)^ρ * b (2^(n+1)) ≤ (2:ℝ)^(ρ*n) * (2:ℝ)^ρ * b (2^n) := by gcongr
          _ = (2:ℝ)^ρ * ((2:ℝ)^(ρ*n) * b (2^n)) := by ring
          _ ≤ (2:ℝ)^ρ * ((2:ℝ)^(ρ * count b ρ n) * b 1) := by gcongr
          _ = _ := by ring
      · have hr' := hr
        simp only [Record, not_forall, not_le] at hr'
        obtain ⟨l, hl, hlt⟩ := hr'
        have hln : l ≤ n := by
          rcases Nat.lt_or_ge n l with h2 | h2
          · obtain rfl : l = n+1 := by omega
            exact absurd hlt (lt_irrefl _)
          · exact h2
        exact hlt.le.trans ((ih l hln).trans hmono)
    · exact (ih m h1).trans hmono

/-- The loss in the lower bound is sublinear in the dyadic index. -/
theorem loss {δ : ℝ} (hδ : 0 < δ) (C A : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, A + C * √(Real.log ((2^n : ℕ) : ℝ) * Real.log (Real.log ((2^n : ℕ) : ℝ))) ≤
      δ * n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set η := δ / (2 * C * Real.log 2)
  have hη : 0 < η := by positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hx : Tendsto (fun n : ℕ => (n:ℝ) * Real.log 2) atTop atTop := hn.atTop_mul_const h2
  filter_upwards [hx.eventually (Real.isLittleO_log_id_atTop.bound (c := η^2) (by positivity)),
    hx.eventually_ge_atTop 1, hn.eventually_ge_atTop (2 * A / δ)] with n h1 h3 h4
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (Real.log_nonneg h3),
    abs_of_nonneg (by linarith)] at h1
  rw [div_le_iff₀ hδ] at h4
  push_cast
  rw [Real.log_pow]
  have h5 : √(n * Real.log 2 * Real.log (n * Real.log 2)) ≤ η * (n * Real.log 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc _ ≤ n * Real.log 2 * (η^2 * (n * Real.log 2)) := by gcongr
      _ = _ := by ring
  have h6 : C * (η * (n * Real.log 2)) = δ * n / 2 := by
    simp only [η]; field_simp
  have h7 := mul_le_mul_of_nonneg_left h5 hC.le
  linarith

/-- The records have lower density at least `(ρ - 2) / ρ`. -/
theorem density (hbm : ∀ m n : ℕ, 1 ≤ m → m ≤ n → b n ≤ b m) (hb : ∀ n, 0 ≤ b n)
    (hlow : ∃ a > 0, ∃ C > 0, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      a * (R:ℝ)^(-2:ℤ) * Real.exp (-C * Real.sqrt (Real.log R * Real.log (Real.log R))) ≤ b R)
    (hρ : 2 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((ρ-2)/ρ - ε) * n ≤ (count b ρ n : ℝ) := by
  obtain ⟨a, ha, C, hC, R₀, h⟩ := hlow
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  filter_upwards [loss (δ := ε * (ρ * Real.log 2)) (by positivity) C (Real.log (b 1) - Real.log a) hC,
    eventually_ge_atTop R₀] with n h1 h3
  have h4 := h (2^n) (h3.trans Nat.lt_two_pow_self.le)
  have h5 := le_count hbm hb hρ n n le_rfl
  have hp : (0:ℝ) < (2:ℝ)^(ρ*n) := by positivity
  set E := √(Real.log ((2^n : ℕ) : ℝ) * Real.log (Real.log ((2^n : ℕ) : ℝ)))
  have h6 : (2:ℝ)^(ρ*n) * (a * ((2^n : ℕ) : ℝ)^(-2:ℤ) * Real.exp (-C * E)) ≤
      (2:ℝ)^(ρ * count b ρ n) * b 1 := (mul_le_mul_of_nonneg_left h4 hp.le).trans h5
  have hz : (0:ℝ) < ((2^n : ℕ) : ℝ)^(-2:ℤ) := by positivity
  have hb1 : 0 < b 1 := by
    have : 0 < (2:ℝ)^(ρ * count b ρ n) * b 1 := lt_of_lt_of_le (by positivity) h6
    exact pos_of_mul_pos_right this (by positivity)
  have h7 := Real.log_le_log (by positivity) h6
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul ha.ne' hz.ne', Real.log_exp, Real.log_zpow, Real.log_mul (by positivity) hb1.ne',
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h7
  push_cast at h7
  rw [Real.log_pow] at h7
  have h8 : ((ρ-2)/ρ - ε) * n * (ρ * Real.log 2) ≤ count b ρ n * (ρ * Real.log 2) := by
    have : (ρ-2)/ρ * ρ = ρ-2 := by field_simp
    linear_combination h7 + h1 + n * Real.log 2 * this
  exact le_of_mul_le_mul_right h8 (by positivity)

/-- There are infinitely many records. -/
theorem infinite (hbm : ∀ m n : ℕ, 1 ≤ m → m ≤ n → b n ≤ b m) (hb : ∀ n, 0 ≤ b n)
    (hlow : ∃ a > 0, ∃ C > 0, ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      a * (R:ℝ)^(-2:ℤ) * Real.exp (-C * Real.sqrt (Real.log R * Real.log (Real.log R))) ≤ b R)
    (hρ : 2 < ρ) : {n | Record b ρ n}.Infinite := by
  classical
  intro hf
  have hκ : 0 < (ρ-2)/ρ := div_pos (by linarith) (by linarith)
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hκ)
  obtain ⟨n, h1, h2⟩ := ((density hbm hb hlow hρ (half_pos hκ)).and
    (hn.eventually_gt_atTop (hf.toFinset.card : ℝ))).exists
  have h3 : count b ρ n ≤ hf.toFinset.card := by
    refine Finset.card_le_card fun m hm => ?_
    simpa using (Finset.mem_filter.1 hm).2
  have h4 : (count b ρ n : ℝ) ≤ hf.toFinset.card := by exact_mod_cast h3
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current
end
