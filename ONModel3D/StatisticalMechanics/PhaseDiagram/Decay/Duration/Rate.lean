module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Scale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! From the moments of the time to the rates, summable/duration.md (2). The order of
the moment is the logarithm of the lost factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory

/-- The choice of the order in the moments. -/
theorem order_bound {D P Λ : ℝ} {E : ℕ} (hD : 1 ≤ D) (hP : 1 ≤ P)
    (h : ∀ l : ℕ, 1 ≤ l → Λ ^ (2 * l) ≤ (D * l ^ E) ^ (2 * l) * ((1 + Λ) * P)) :
    Λ ≤ 2 * Real.exp 1 * D ^ 2 * 2 ^ (2 * E) * (1 + Real.log P) ^ (2 * E) := by
  have hlog : 0 ≤ Real.log P := Real.log_nonneg hP
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hP0 : 0 < P := one_pos.trans_le hP
  rcases lt_or_ge Λ 1 with hΛ | hΛ
  · refine hΛ.le.trans ?_
    have h1 : (1 : ℝ) ≤ 2 * Real.exp 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hD)) (one_le_pow₀ one_le_two))
      (one_le_pow₀ (by linarith))
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set l := ⌈1 + Real.log P⌉₊
  have hl : 1 + Real.log P ≤ l := Nat.le_ceil _
  have hl1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hu : (l : ℝ) ≤ 2 * (1 + Real.log P) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 + Real.log P by linarith)
    linarith
  set Y := D * (l : ℝ) ^ E
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by exact_mod_cast hl1))
  have hn : 2 * l - 1 ≠ 0 := by omega
  have hkey : Λ ^ (2 * l - 1) ≤ (2 * Real.exp 1 * Y ^ 2) ^ (2 * l - 1) := by
    refine le_of_mul_le_mul_right ?_ hΛ0
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2 : (2 : ℝ) ≤ 2 ^ (2 * l - 1) := le_self_pow₀ one_le_two hn
    have h3 : P ≤ Real.exp 1 ^ (2 * l - 1) := by
      rw [← Real.exp_natCast_mul, mul_one, ← Real.log_le_iff_le_exp hP0]
      have : ((2 * l - 1 : ℕ) : ℝ) = 2 * l - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]
      linarith
    have h4 : Y ^ (2 * l) ≤ (Y ^ 2) ^ (2 * l - 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hY (by omega)
    calc
      _ ≤ Y ^ (2 * l) * ((1 + Λ) * P) := h l hl1
      _ ≤ Y ^ (2 * l) * ((2 * Λ) * P) := by gcongr; linarith
      _ = 2 * P * Y ^ (2 * l) * Λ := by ring
      _ ≤ 2 ^ (2 * l - 1) * Real.exp 1 ^ (2 * l - 1) * (Y ^ 2) ^ (2 * l - 1) * Λ := by gcongr
      _ = _ := by rw [mul_pow (2 * Real.exp 1), mul_pow 2]
  refine (le_of_pow_le_pow_left₀ hn (by positivity) hkey).trans ?_
  have h5 : Y ^ 2 ≤ D ^ 2 * (2 * (1 + Real.log P)) ^ (2 * E) := by
    rw [mul_pow, ← pow_mul, mul_comm E 2]
    gcongr
  calc
    _ ≤ 2 * Real.exp 1 * (D ^ 2 * (2 * (1 + Real.log P)) ^ (2 * E)) := by gcongr
    _ = _ := by rw [mul_pow 2]; ring

variable {N : ℕ+} {i j m : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {k B : ℕ} {r b g C K c : ℝ} {I V Q : Finset Site}

/-- The constant of (2). -/
def rateCost (k B : ℕ) (C K c : ℝ) : ℝ :=
  2 * Real.exp 1 * (16 * cost k C K * K ^ 2 * (√2 * K / c + 1)) ^ 2 *
    2 ^ (2 * (2 * k + B + 1)) * (2 * k) ^ (2 * (2 * k + B + 1))

/-- Equation (2) at one scale, from the lower bound of the time by the rate. -/
theorem rate_le (hq : Inequalities i j m ν) (ht : IsTranslationInvariant ν)
    (hf : Frame i j ν B C K r b g I V Q) (hgr : r * g ≤ K) (hW : 0 ≤ W)
    (h1 : two i j ν (unit 0) W = 1) (hO : ∀ x ∈ I, two i j ν (unit x) W ≤ C) (hk : 2 ≤ k)
    (hA : 0 < arm i j ν W k) (hB : 0 < arm i j ν W (k - 1)) (hc : 0 < c)
    (hs : ∀ x ∈ I, c * (b / (√2 * g)) * visit i j ν W k x ≤ stay i j m ν W k x) :
    (∑ x ∈ I, visit i j ν W k x) / r ^ 2 ≤ rateCost k B C K c *
      (1 + Real.log (b / (√2 * g))⁻¹ + Real.log (arm i j ν W (k - 1))⁻¹) ^
        (2 * (2 * k + B + 1)) := by
  have hr : 0 < r := one_pos.trans_le hf.scale
  have hK0 : 0 < K := one_pos.trans_le hf.const
  have hb := hf.double_pos
  have hg := hf.axial_pos
  have hk1 : 1 ≤ k := one_le_two.trans hk
  have hcost := one_le_cost hk1 hf.cost hf.const
  set Λ := (∑ x ∈ I, visit i j ν W k x) / r ^ 2
  set u := (b / (√2 * g))⁻¹
  set v := (arm i j ν W (k - 1))⁻¹
  have hu : 1 ≤ u := (one_le_inv₀ (by positivity)).mpr ((div_le_one (by positivity)).mpr hf.double_le)
  have hv : 1 ≤ v := (one_le_inv₀ hB).mpr (arm_le_one hq.row hW h1 _)
  have hvis (y : Site) : 0 ≤ visit i j ν W k y := by
    refine div_nonneg (hq.positive _ _
      (fun v hv => (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg 0) fun v hv => ?_)
      (mul_nonneg (Nat.cast_nonneg _) hA.le)
    rcases Multiset.mem_add.mp hv with hv | hv
    · exact (Multiset.eq_of_mem_replicate hv) ▸ unit_nonneg y
    · exact (Multiset.eq_of_mem_replicate hv) ▸ hW
  have hΛ : 0 ≤ Λ := div_nonneg (Finset.sum_nonneg fun y _ => hvis y) (by positivity)
  have hlow : Λ ≤ (√2 * K / c + 1) * ((∑ x ∈ I, stay i j m ν W k x) / (r ^ 3 * b)) := by
    have hsum : c * (b / (√2 * g)) * (r ^ 2 * Λ) ≤ ∑ x ∈ I, stay i j m ν W k x := by
      have he : r ^ 2 * Λ = ∑ x ∈ I, visit i j ν W k x := by simp only [Λ]; field_simp
      rw [he, Finset.mul_sum]
      exact Finset.sum_le_sum hs
    have hS : 0 ≤ (∑ x ∈ I, stay i j m ν W k x) / (r ^ 3 * b) :=
      div_nonneg (le_trans (by positivity) hsum) (by positivity)
    calc
      Λ ≤ √2 * K / c * (c * (b / (√2 * g)) * (r ^ 2 * Λ) / (r ^ 3 * b)) := by
        have he : √2 * K / c * (c * (b / (√2 * g)) * (r ^ 2 * Λ) / (r ^ 3 * b)) =
            K / (r * g) * Λ := by field_simp
        rw [he]
        exact le_mul_of_one_le_left hΛ ((one_le_div (by positivity)).mpr hgr)
      _ ≤ √2 * K / c * ((∑ x ∈ I, stay i j m ν W k x) / (r ^ 3 * b)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hS
  have hD : 1 ≤ 16 * cost k C K * K ^ 2 * (√2 * K / c + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hcost) (one_le_pow₀ hf.const))
      (le_add_of_nonneg_left (by positivity))
  have hP : 1 ≤ u ^ (2 * k) * v ^ (k - 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ hv)
  have h := order_bound (Λ := Λ) (E := 2 * k + B + 1) hD hP fun l hl => by
    refine (pow_le_pow_left₀ hΛ hlow _).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (time_moment hq ht hf hW h1 hO hk hl hA hB)
      (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← mul_pow]
    congr 2
    ring
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hlv : 0 ≤ Real.log v := Real.log_nonneg hv
  have hL : 1 + Real.log (u ^ (2 * k) * v ^ (k - 1)) ≤
      2 * k * (1 + Real.log u + Real.log v) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ 2 * k := by
      have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : (1 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 1 ≤ 2 * k)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 hlv]
  refine h.trans ?_
  have h0 : 0 ≤ 1 + Real.log (u ^ (2 * k) * v ^ (k - 1)) := by
    linarith [Real.log_nonneg hP]
  calc
    _ ≤ 2 * Real.exp 1 * (16 * cost k C K * K ^ 2 * (√2 * K / c + 1)) ^ 2 *
        2 ^ (2 * (2 * k + B + 1)) *
        (2 * k * (1 + Real.log u + Real.log v)) ^ (2 * (2 * k + B + 1)) := by gcongr
    _ = _ := by rw [mul_pow (2 * (k : ℝ)), rateCost]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
