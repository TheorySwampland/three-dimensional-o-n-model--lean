module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Dyadic

/-! The sum of the squares of a joint cumulant of order at least four over a cube of the size of
the record, corollaries 2 and 5 of research/phase-diagram/work/deficit-merge.md. The positions are
divided into dyadic diameters and cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory
open Model

/-- The dyadic term: the diameters `R / q` have a negative power of `q`. -/
theorem dyadic_term {ρ R b w u θ κ q : ℝ} {d : ℕ} (hd : 4 ≤ d) (hρ : ρ ≤ 1.0001) (hR : 0 < R)
    (hb : 0 < b) (hw : 0 < w) (hu : 0 < u) (hθ : 0 ≤ θ) (hθ1 : θ ≤ d / 8) (hκ : κ = 1 / 20000)
    (hq : 1 ≤ q) : q ^ 3 * ((b * (R / (R / q)) ^ ρ) ^ (2 * d) *
      (min 1 (w * R / (R / q)) ^ θ * min 1 (u * R / (R / q)) ^ κ) * (R / q) ^ (3 * d)) ≤
        (R ^ 3 * b ^ 2) ^ d * (w ^ (θ / 10) * u ^ κ) * q ^ (-(1/2) : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hκ0 : 0 < κ := by rw [hκ]; norm_num
  have e1 : R / (R / q) = q := by field_simp
  have e2 (v : ℝ) : v * R / (R / q) = v * q := by field_simp
  rw [e1, e2, e2]
  have h1 (v p p' : ℝ) (hv : 0 < v) (hp : 0 ≤ p') (hpp : p' ≤ p) :
      min 1 (v * q) ^ p ≤ v ^ p' * q ^ p' := by
    rw [← Real.mul_rpow hv.le hq0.le]
    have h2 : 0 < min 1 (v * q) := lt_min one_pos (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_ge h2 (min_le_left _ _) hpp).trans
      (Real.rpow_le_rpow h2.le (min_le_right _ _) hp)
  have h3 := h1 w θ (θ / 10) hw (by positivity) (by linarith)
  have h4 := h1 u κ κ hu hκ0.le le_rfl
  have e3 : q ^ 3 * ((b * q ^ ρ) ^ (2 * d) * ((w ^ (θ / 10) * q ^ (θ / 10)) * (u ^ κ * q ^ κ)) *
      (R / q) ^ (3 * d)) = (R ^ 3 * b ^ 2) ^ d * (w ^ (θ / 10) * u ^ κ) *
        q ^ (3 + 2 * ρ * d + θ / 10 + κ - 3 * d) := by
    have e4 : q ^ (3 + 2 * ρ * d + θ / 10 + κ - 3 * d) =
        q ^ 3 * (q ^ ρ) ^ (2 * d) * q ^ (θ / 10) * q ^ κ / q ^ (3 * d) := by
      rw [Real.rpow_sub hq0, Real.rpow_add hq0, Real.rpow_add hq0, Real.rpow_add hq0,
        show (3:ℝ) * d = ((3 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        ← Real.rpow_natCast (q ^ ρ), ← Real.rpow_mul hq0.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast]
      congr 5; push_cast; ring
    rw [e4, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    field_simp
  calc _ ≤ q ^ 3 * ((b * q ^ ρ) ^ (2 * d) * ((w ^ (θ / 10) * q ^ (θ / 10)) * (u ^ κ * q ^ κ)) *
        (R / q) ^ (3 * d)) := by
        have h5 : 0 ≤ min 1 (u * q) ^ κ := Real.rpow_nonneg (by positivity) _
        gcongr
    _ ≤ _ := by
        rw [e3]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq ?_) (by positivity)
        have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
        have h6 : ρ * d ≤ 1.0001 * d := mul_le_mul_of_nonneg_right hρ (by linarith)
        rw [hκ]
        nlinarith

theorem geometric_half (K : ℕ) : ∑ k ∈ range K, ((2:ℝ) ^ k) ^ (-(1/2) : ℝ) ≤ 4 := by
  have e (k : ℕ) : ((2:ℝ) ^ k) ^ (-(1/2) : ℝ) = ((2:ℝ) ^ (-(1/2) : ℝ)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_mul two_pos.le, mul_comm]
  simp only [e]
  set r := (2:ℝ) ^ (-(1/2) : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 3/4 := by
    have h1 : r ^ 2 = 1/2 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      norm_num [Real.rpow_neg_one]
    nlinarith
  rw [geom_sum_eq (by linarith), div_le_iff_of_neg (by linarith)]
  have : 0 < r ^ K := by positivity
  linarith

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

open scoped Classical in
/-- The positions are divided by the diameter and by the cube of one label. -/
theorem sum_levels {ι : Type} {R : ℕ} (hR : 1 ≤ R) (a : ι) {X : Finset (ι → Site)}
    (hX : ∀ x ∈ X, ∀ k c, |(x k c : ℝ)| ≤ R) (f : (ι → Site) → ℝ) : ∑ x ∈ X, f x =
      ∑ k ∈ range (Nat.log 2 R + 1), ∑ o ∈ grid k,
        ∑ x ∈ X with level R x = k ∧ cell R k (x a) = o, f x := by
  rw [← sum_fiberwise_of_maps_to (g := level R) (t := range (Nat.log 2 R + 1))
    fun x _ => mem_range.2 (Nat.lt_succ_of_le (level_le R x))]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_fiberwise_of_maps_to (g := fun x => cell R k (x a)) (t := grid k) fun x hx =>
    cell_mem hR (Nat.lt_succ_iff.1 (mem_range.1 hk)) (hX x (mem_filter.1 hx).1 a)]
  exact sum_congr rfl fun o _ => by rw [filter_filter]

/-- The sum of the squares over all positions in the cube of the record. -/
theorem kernel_square (h : Setting β ν i j) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ (n₀ : ℕ) (C : ℝ), 1 ≤ n₀ ∧ 1 ≤ C ∧ ∀ n ≥ n₀, ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 4 ≤ Fintype.card ι → Fintype.card ι ≤ n →
        ∀ (T : Finset ι) (a : ι) (t : ℝ) (w u : ℝ), 1 / R ≤ w → 1 / R ≤ u →
          ∀ X : Finset (ι → Site), (∀ x ∈ X, ∀ k c, |(x k c : ℝ)| ≤ R) →
            (∀ x ∈ X, ∀ k ∉ T, 0 < x k 0 ∧ (x k 0 : ℝ) ≤ w * R) →
              (∀ x ∈ X, t < x a 0 ∧ (x a 0 : ℝ) ≤ t + u * R) →
                ∑ x ∈ X, kernel i j ν x ^ 2 ≤ 256 * (C * n) ^ (3006 * Fintype.card ι) *
                  (unit i j ν R ^ Fintype.card ι * (w ^ (thin ι T / 10) * u ^ (1/20000 : ℝ))) := by
  classical
  obtain ⟨n₀, C, hn₀, hC, hcl⟩ := cell_sum h hρ0 hρ C₀
  refine ⟨n₀, C, hn₀, hC, ?_⟩
  intro n hn R hR hrec ι _ _ h4 hdn T a t w u hw hu X hbox hlay hband
  set d := Fintype.card ι
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  have hq (k : ℕ) : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  set A := (C * n) ^ (3006 * d) with hA
  have hA0 : 0 ≤ A := by positivity
  have hth0 : 0 ≤ thin ι T := thin_nonneg T
  have hth1 : thin ι T ≤ d / 8 := by
    rw [thin_many T h4]
    exact max_le (by positivity) (by
      have : (0:ℝ) ≤ #T := Nat.cast_nonneg _
      linarith)
  set F := unit i j ν R ^ d * (w ^ (thin ι T / 10) * u ^ (1/20000 : ℝ))
  have hF : 0 ≤ F := by
    have : 0 ≤ unit i j ν R := by unfold unit; positivity
    positivity
  rw [sum_levels hR a hbox]
  calc _ ≤ ∑ k ∈ range (Nat.log 2 R + 1), 27 * A * F * ((2:ℝ) ^ k) ^ (-(1/2) : ℝ) :=
        sum_le_sum fun k hk => by
        have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
        set P := share R (double i j ν R) ρ w u (thin ι T) d k with hP
        have hone (o : Site) : ∑ x ∈ X with level R x = k ∧ cell R k (x a) = o,
            kernel i j ν x ^ 2 ≤ A * P :=
          hcl n hn R hR hrec ι (by omega) hdn T a a t w u hw hu k o _
            (fun x hx => hbox x (mem_filter.1 hx).1) (fun x hx => hlay x (mem_filter.1 hx).1)
            (fun x hx => hband x (mem_filter.1 hx).1) (fun x hx => (mem_filter.1 hx).2) hk'
        have h1 := dyadic_term (κ := 1/20000) h4 hρ hR0 hb hw0 hu0 hth0 hth1 rfl (hq k)
        have h2 : 0 ≤ P := by
          have a1 : 0 ≤ min 1 (w * R / (R / 2 ^ k)) ^ thin ι T := Real.rpow_nonneg (by positivity) _
          have a2 : 0 ≤ min 1 (u * R / (R / 2 ^ k)) ^ (1/20000 : ℝ) :=
            Real.rpow_nonneg (by positivity) _
          rw [hP, share]; positivity
        refine (sum_le_sum fun o _ => hone o).trans ?_
        rw [sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (card_grid k) (mul_nonneg hA0 h2)).trans ?_
        calc _ = 27 * A * (((2:ℝ) ^ k) ^ 3 * P) := by ring
          _ ≤ 27 * A * (F * ((2:ℝ) ^ k) ^ (-(1/2) : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
    _ ≤ 27 * A * F * 4 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_half _) (by positivity)
    _ ≤ 256 * A * F := by nlinarith [mul_nonneg hA0 hF]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
