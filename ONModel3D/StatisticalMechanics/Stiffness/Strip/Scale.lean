module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The choice of the distance b of the representatives and of the threshold T of the
weights as powers of the scale R, continuity/strip-tail.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Filter
open scoped Topology

/-- The distance of the representatives. -/
def range (R : ℕ) : ℕ := ⌈(R:ℝ) ^ (1/200 : ℝ)⌉₊

/-- The threshold of the weights. -/
def limit (R : ℕ) : ℝ := (R:ℝ) ^ (99/50 : ℝ)

theorem range_bounds {R : ℕ} (hR : 1 ≤ R) :
    1 ≤ range R ∧ (R:ℝ) ^ (1/200 : ℝ) ≤ range R ∧ (range R : ℝ) ≤ 2 * (R:ℝ) ^ (1/200 : ℝ) := by
  have h1 : (1:ℝ) ≤ (R:ℝ) ^ (1/200 : ℝ) := Real.one_le_rpow (by exact_mod_cast hR) (by norm_num)
  have h2 : (R:ℝ) ^ (1/200 : ℝ) ≤ range R := Nat.le_ceil _
  have h3 := Nat.ceil_lt_add_one (by linarith : 0 ≤ (R:ℝ) ^ (1/200 : ℝ))
  refine ⟨by exact_mod_cast h1.trans h2, h2, ?_⟩
  change ((⌈(R:ℝ) ^ (1/200 : ℝ)⌉₊ : ℕ) : ℝ) ≤ _
  linarith

theorem eventually_scale : ∀ᶠ R : ℕ in atTop,
    range R + 2 ≤ R ∧ 2 ≤ limit R ∧ Real.log (limit R) ≤ range R := by
  have hR : Tendsto (fun R : ℕ => (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_rpow_atTop (show (0:ℝ) < 199/200 by norm_num)).comp hR).eventually_ge_atTop 4
  have h2 := ((tendsto_rpow_atTop (show (0:ℝ) < 99/50 by norm_num)).comp hR).eventually_ge_atTop 2
  have h3 : ∀ᶠ R : ℕ in atTop, Real.log R ≤ 1/2 * (R:ℝ) ^ (1/200 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/200 by norm_num)).bound (show (0:ℝ) < 1/2 by norm_num)
    filter_upwards [hR.eventually h, eventually_ge_atTop 1] with R hR hR1
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hR1)),
      Real.norm_of_nonneg (by positivity)] at hR
    exact hR
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with R g1 g2 g3 hR1
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  obtain ⟨b1, b2, b3⟩ := range_bounds hR1
  refine ⟨?_, g2, ?_⟩
  · have h4 : 4 * (R:ℝ) ^ (1/200 : ℝ) ≤ R := by
      calc 4 * (R:ℝ) ^ (1/200 : ℝ) ≤ (R:ℝ) ^ (199/200 : ℝ) * (R:ℝ) ^ (1/200 : ℝ) :=
            mul_le_mul_of_nonneg_right g1 (by positivity)
        _ = R := by
            rw [← Real.rpow_add hR0]
            norm_num
    have h5 : (1:ℝ) ≤ (R:ℝ) ^ (1/200 : ℝ) := Real.one_le_rpow (by exact_mod_cast hR1) (by norm_num)
    have h6 : (range R : ℝ) + 2 ≤ R := by linarith
    exact_mod_cast h6
  · rw [limit, Real.log_rpow hR0]
    linarith

variable {R : ℕ} {l : ℝ}

/-- The loss of the paths is paid by the energy of one scale. -/
theorem range_energy (hR : 1 ≤ R) :
    range R * limit R * (2 * range R + 1) ^ 3 / (R:ℝ) ^ 3 * R ≤ 432 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  obtain ⟨b1, b2, b3⟩ := range_bounds hR
  let b : ℝ := range R
  have hb1 : (1:ℝ) ≤ b := by
    change (1:ℝ) ≤ ((range R : ℕ) : ℝ)
    exact_mod_cast b1
  have h1 : b * (2 * b + 1) ^ 3 ≤ 27 * b ^ 4 := by
    have h2 : (2 * b + 1) ^ 3 ≤ (3 * b) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ b)
    refine h3.trans_eq (by ring)
  have h2 : b ^ 4 ≤ 16 * (R:ℝ) ^ (1/50 : ℝ) := by
    refine (pow_le_pow_left₀ (by linarith) b3 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((R:ℝ) ^ (1/200 : ℝ)), ← Real.rpow_mul hR0.le]
    norm_num
  have h3 : (R:ℝ) ^ (1/50 : ℝ) * limit R = (R:ℝ) ^ 2 := by
    rw [limit, ← Real.rpow_add hR0, ← Real.rpow_natCast]
    norm_num
  have hT : 0 ≤ limit R := Real.rpow_nonneg hR0.le _
  have h4 : b * limit R * (2 * b + 1) ^ 3 ≤ 432 * (R:ℝ) ^ 2 := by
    calc b * limit R * (2 * b + 1) ^ 3 = b * (2 * b + 1) ^ 3 * limit R := by ring
      _ ≤ 27 * (16 * (R:ℝ) ^ (1/50 : ℝ)) * limit R := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) hT
          linarith
      _ = 432 * ((R:ℝ) ^ (1/50 : ℝ) * limit R) := by ring
      _ = _ := by rw [h3]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ 432 * (R:ℝ) ^ 2 * R := mul_le_mul_of_nonneg_right h4 hR0.le
    _ = _ := by ring

/-- A small power of the distance is larger than the inverse scale. -/
theorem inv_le_rpow (hR : 1 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ (R:ℝ) ^ (201/100 : ℝ)) :
    ((R:ℝ) ^ (2/5 : ℝ))⁻¹ ≤ l ^ (-(1/200) : ℝ) := by
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hl0 : 0 < l := by linarith
  rw [Real.rpow_neg hl0.le]
  refine inv_anti₀ (by positivity) ((Real.rpow_le_rpow hl0.le hl' (by norm_num)).trans ?_)
  rw [← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)

/-- The count of the sites near large weights in all tiles. -/
theorem range_crowd (hR : 1 ≤ R) (hl : 1 ≤ l) (hl' : l ≤ (R:ℝ) ^ (201/100 : ℝ)) :
    16 * (range R : ℝ) ^ 2 * (2 * range R + 1) ^ 6 / (R:ℝ) ^ 6 * (343 * l ^ 3 *
      ((2 * range R + 1) ^ 3 * (125 * (R:ℝ) ^ 3) * limit R ^ (-(9/5) : ℝ) +
        (125 * (R:ℝ) ^ 3) ^ 2 * limit R ^ (-(18/5) : ℝ))) ≤ 10 ^ 18 * l ^ (-(1/200) : ℝ) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨b1, b2, b3⟩ := range_bounds hR
  let b : ℝ := range R
  let x (a : ℝ) : ℝ := (R:ℝ) ^ a
  have hx (a) : 0 < x a := Real.rpow_pos_of_pos hR0 a
  have hxx (a a') : x a * x a' = x (a + a') := (Real.rpow_add hR0 a a').symm
  have hb1 : (1:ℝ) ≤ b := by
    change (1:ℝ) ≤ ((range R : ℕ) : ℝ)
    exact_mod_cast b1
  have hpow (k : ℕ) : b ^ k ≤ 2 ^ k * x (k / 200) := by
    refine (pow_le_pow_left₀ (by linarith) b3 k).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((R:ℝ) ^ (1/200 : ℝ)), ← Real.rpow_mul hR0.le]
    simp only [x]
    congr 2
    ring
  have h1 : 16 * b ^ 2 * (2 * b + 1) ^ 6 ≤ 2985984 * x (8/200) := by
    have h2 : (2 * b + 1) ^ 6 ≤ (3 * b) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * b ^ 2)
    have h4 := hpow 8
    norm_num at h4 ⊢
    calc 16 * b ^ 2 * (2 * b + 1) ^ 6 ≤ 16 * b ^ 2 * (3 * b) ^ 6 := h3
      _ = 11664 * b ^ 8 := by ring
      _ ≤ 11664 * (256 * x (1/25)) := by linarith
      _ = _ := by ring
  have h2 : (2 * b + 1) ^ 3 ≤ 216 * x (3/200) := by
    have h3 : (2 * b + 1) ^ 3 ≤ (3 * b) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h4 := hpow 3
    norm_num at h4 ⊢
    calc (2 * b + 1) ^ 3 ≤ (3 * b) ^ 3 := h3
      _ = 27 * b ^ 3 := by ring
      _ ≤ 27 * (8 * x (3/200)) := by linarith
      _ = _ := by ring
  have h3 : l ^ 3 ≤ x (603/100) := by
    refine (pow_le_pow_left₀ (by linarith) hl' 3).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num [x]
  have e1 : limit R ^ (-(9/5) : ℝ) = x (-(891/250)) := by
    rw [limit, ← Real.rpow_mul hR0.le]
    norm_num [x]
  have e2 : limit R ^ (-(18/5) : ℝ) = x (-(891/125)) := by
    rw [limit, ← Real.rpow_mul hR0.le]
    norm_num [x]
  have e3 : (R:ℝ) ^ 3 = x 3 := by simp only [x]; exact_mod_cast (Real.rpow_natCast (R:ℝ) 3).symm
  have e6 : ((R:ℝ) ^ 6)⁻¹ = x (-6) := by
    simp only [x]
    rw [Real.rpow_neg hR0.le]
    exact_mod_cast congrArg _ (Real.rpow_natCast (R:ℝ) 6).symm
  have hsmall (a : ℝ) (ha : a ≤ -(2/5)) : x a ≤ l ^ (-(1/200) : ℝ) := by
    refine le_trans ?_ (inv_le_rpow hR hl hl')
    rw [← Real.rpow_neg hR0.le]
    exact Real.rpow_le_rpow_of_exponent_le hR1 ha
  rw [e1, e2, e3, div_eq_mul_inv, e6]
  have hb0 : 0 ≤ b := by linarith
  have g1 : (2 * b + 1) ^ 3 * (125 * x 3) * x (-(891/250)) ≤ 27000 * (x (3/200) * x 3 * x (-(891/250))) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 125 * x 3))
      (hx (-(891/250))).le
    refine this.trans_eq (by ring)
  have g2 : (125 * x 3) ^ 2 * x (-(891/125)) = 15625 * (x 3 * x 3 * x (-(891/125))) := by ring
  have g0 : 0 ≤ (2 * b + 1) ^ 3 * (125 * x 3) * x (-(891/250)) + (125 * x 3) ^ 2 * x (-(891/125)) := by
    have := (hx 3).le
    have := (hx (-(891/250))).le
    have := (hx (-(891/125))).le
    positivity
  have hx6 := (hx (-6)).le
  calc 16 * b ^ 2 * (2 * b + 1) ^ 6 * x (-6) * (343 * l ^ 3 *
        ((2 * b + 1) ^ 3 * (125 * x 3) * x (-(891/250)) + (125 * x 3) ^ 2 * x (-(891/125))))
      ≤ 2985984 * x (8/200) * x (-6) * (343 * x (603/100) *
        (27000 * (x (3/200) * x 3 * x (-(891/250))) + 15625 * (x 3 * x 3 * x (-(891/125))))) := by
        rw [g2] at g0 ⊢
        refine mul_le_mul (mul_le_mul_of_nonneg_right h1 hx6) (mul_le_mul
          (mul_le_mul_of_nonneg_left h3 (by norm_num)) (add_le_add g1 le_rfl) g0 (by positivity))
            (mul_nonneg (by positivity) g0) (by positivity)
    _ = 2985984 * 343 * 27000 * (x (8/200) * x (-6) * x (603/100) * x (3/200) * x 3 * x (-(891/250))) +
        2985984 * 343 * 15625 * (x (8/200) * x (-6) * x (603/100) * x 3 * x 3 * x (-(891/125))) := by ring
    _ ≤ 2985984 * 343 * 27000 * l ^ (-(1/200) : ℝ) + 2985984 * 343 * 15625 * l ^ (-(1/200) : ℝ) := by
        simp only [hxx]
        refine add_le_add (mul_le_mul_of_nonneg_left (hsmall _ (by norm_num)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hsmall _ (by norm_num)) (by norm_num))
    _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The contribution of the exceptional environments is negligible. -/
theorem exceptional_le {r C M x o s B B' ε ϑ : ℝ} (hr : 1 ≤ r) (hl : l ^ 3 ≤ r ^ 9) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hx : x ≤ 6859 * l ^ 3 * r ^ 3)
    (ho : o ≤ 6859 * l ^ 3 * r ^ 3) (hs : s ≤ 343 * l ^ 3) (hB : r ^ 40 ≤ B) (hB' : r ^ 40 ≤ B')
    (hε : 0 ≤ ε) (h1 : 1 / r ≤ ε) (h2 : 1 / r ≤ ϑ) :
    x * (√(C * (o / B + s / B')) * M) / r ^ 3 ≤ 6859 * √(7202 * C) * M * ε * ϑ := by
  have hr0 : 0 < r := by linarith
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr
  have a1 : 6859 * l ^ 3 * r ^ 3 ≤ 6859 * r ^ 9 * r ^ 3 := by gcongr
  have a2 : o / B ≤ 6859 * r ^ 9 * r ^ 3 / r ^ 40 :=
    div_le_div₀ (by positivity) (ho.trans a1) (by positivity) hB
  have a3 : s / B' ≤ 343 * r ^ 9 * r ^ 3 / r ^ 40 := by
    refine div_le_div₀ (by positivity) (hs.trans ?_) (by positivity) hB'
    refine (mul_le_mul_of_nonneg_left hl (by norm_num)).trans ?_
    exact le_mul_of_one_le_right (by positivity) hr3
  have a4 : C * (o / B + s / B') ≤ 7202 * C / (r ^ 14) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add a2 a3) hC).trans_eq ?_
    field_simp
    ring
  have a5 : √(C * (o / B + s / B')) ≤ √(7202 * C) / r ^ 14 := by
    refine (Real.sqrt_le_sqrt a4).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have a6 : r ^ 9 / r ^ 14 ≤ ε * ϑ := by
    have e : r ^ 9 / r ^ 14 = (1 / r) ^ 5 := by field_simp
    have e8 : 1 / r ≤ 1 := (div_le_one hr0).mpr hr
    rw [e]
    refine (pow_le_pow_of_le_one (by positivity) e8 (by norm_num : 2 ≤ 5)).trans ?_
    rw [sq]
    exact mul_le_mul h1 h2 (by positivity) hε
  let K := √(7202 * C)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by positivity)]
  have a7 : x * (√(C * (o / B + s / B')) * M) ≤ 6859 * r ^ 9 * r ^ 3 * (K / r ^ 14 * M) :=
    mul_le_mul (hx.trans a1) (mul_le_mul_of_nonneg_right a5 hM) (by positivity) (by positivity)
  have a8 : 6859 * r ^ 9 * r ^ 3 * (K / r ^ 14 * M) = 6859 * K * M * (r ^ 9 / r ^ 14) * r ^ 3 := by ring
  have a9 : 6859 * K * M * (r ^ 9 / r ^ 14) * r ^ 3 ≤ 6859 * K * M * (ε * ϑ) * r ^ 3 := by gcongr
  refine a7.trans (a8.trans_le (a9.trans_eq ?_))
  ring

/-- The sum of the four contributions. -/
theorem combine_le {κ τ ε ϑ a b c d e q r z : ℝ} (hκ : 0 ≤ κ) (hϑ : 0 ≤ ϑ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (h1 : κ ≤ τ * 2 * ε) (h2 : q ≤ b * ϑ) (h3 : r ≤ c * ϑ) (h4 : z ≤ e * ε * ϑ) :
    κ * (2 * (a * ϑ) + q + r) + d * ε * ϑ + z ≤ (τ * 2 * (2 * a + b + c) + d + e) * ε * ϑ := by
  have h5 : κ * (2 * (a * ϑ) + q + r) ≤ κ * ((2 * a + b + c) * ϑ) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ
  have h6 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 * a + b + c) * ϑ)
  linarith

/-- The loss of the walks is a small power of the distance. -/
theorem walk_numbers {a D D₀ C J ω ε δ δ₀ l X S c : ℝ} (ha : 0 ≤ a) (hD0 : 0 ≤ D) (hD₀ : 0 ≤ D₀)
    (hC : 0 ≤ C) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hl : 1 ≤ l) (hδ1 : δ ≤ 1) (hδ0 : 0 < δ) (hδ : δ ≤ δ₀)
    (hD : D ≤ D₀ * l ^ (δ / 4)) (hω : 0 ≤ ω) (hω1 : ω * l ^ 4 ≤ J)
    (hX : X ≤ C * (2 * ε) * l ^ (-δ₀)) (hc : c ≤ 75 * ε * l ^ 2) (hS : S ≤ a * (D * (X + c * ω))) :
    S ≤ a * (D₀ * (2 * C) + 75 * D₀ * J) * ε * l ^ (-(δ / 2)) := by
  have hl0 : 0 < l := by linarith
  have h1 : X ≤ 2 * C * ε * l ^ (-δ) := by
    refine hX.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hδ)
    calc C * (2 * ε) * l ^ (-δ₀) ≤ C * (2 * ε) * l ^ (-δ) := by gcongr
      _ = _ := by ring
  have h2 : c * ω ≤ 75 * J * ε * l ^ (-2 : ℝ) := by
    have h3 : ω ≤ J / l ^ 4 := by rwa [le_div_iff₀ (by positivity)]
    have h4 : l ^ (-2 : ℝ) = l ^ 2 / l ^ 4 := by
      rw [← Real.rpow_natCast l 2, ← Real.rpow_natCast l 4, ← Real.rpow_sub hl0]
      norm_num
    rw [h4]
    calc c * ω ≤ 75 * ε * l ^ 2 * (J / l ^ 4) := mul_le_mul hc h3 hω (by positivity)
      _ = _ := by ring
  have h5 : 0 ≤ 2 * C * ε * l ^ (-δ) + 75 * J * ε * l ^ (-2 : ℝ) := by positivity
  have h6 : D * (X + c * ω) ≤ D₀ * l ^ (δ / 4) * (2 * C * ε * l ^ (-δ) + 75 * J * ε * l ^ (-2 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD0).trans (mul_le_mul_of_nonneg_right hD h5)
  have h7 : l ^ (δ / 4) * l ^ (-δ) ≤ l ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hl0]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have h8 : l ^ (δ / 4) * l ^ (-2 : ℝ) ≤ l ^ (-(δ / 2)) := by
    rw [← Real.rpow_add hl0]
    exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  refine hS.trans ((mul_le_mul_of_nonneg_left h6 ha).trans ?_)
  calc a * (D₀ * l ^ (δ / 4) * (2 * C * ε * l ^ (-δ) + 75 * J * ε * l ^ (-2 : ℝ)))
      = a * (D₀ * (2 * C) * ε * (l ^ (δ / 4) * l ^ (-δ)) +
          75 * D₀ * J * ε * (l ^ (δ / 4) * l ^ (-2 : ℝ))) := by ring
    _ ≤ a * (D₀ * (2 * C) * ε * l ^ (-(δ / 2)) + 75 * D₀ * J * ε * l ^ (-(δ / 2))) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
