module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The choice of the amplitudes for one pair of sites, plateau/tilted.md after (5)
and summable/contact.md (4). The number `U` bounds the products of the responses, `G`
is the propagator, `κ₀` and `κ` are the transverse two-point functions without field
and in the field `t`, and `τ = t ^ 2 * U`. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open Filter
open scoped Topology

theorem exists_right {F : ℝ → ℝ} (hF : Continuous F) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[>] x, F z ≤ F x + ε :=
  ((hF.tendsto x).eventually_le_const (lt_add_of_pos_right _ hε)).filter_mono nhdsWithin_le_nhds

/-- The bounds through the transverse two-point function, at one common amplitude. -/
theorem exists_lateral {C U t ε κ : ℝ} {F : ℝ → ℝ} (hC : 0 ≤ C) (hU : 0 < U) (hε : 0 < ε) (hκ : 0 ≤ κ)
    (hF : ∀ a, 0 < a → F a ≤ C * (κ + a ^ 2 * (4 * U)) ^ 4) :
    ∃ a : ℝ, 0 < a ∧ F a / a ^ 2 ≤ 64 * C * U * κ ^ 3 + ε ∧
      t ^ 2 * F a / a ^ 4 ≤ 256 * C * U ^ 2 * t ^ 2 * κ ^ 2 + ε ∧
      t ^ 4 * F a / a ^ 6 ≤ 1024 * C * U ^ 3 * t ^ 4 * κ + ε := by
  obtain ⟨y, ⟨⟨h1, h2⟩, h3⟩, hy⟩ := (((exists_right (F := fun y => 64 * C * U * y ^ 3)
    (by fun_prop) κ hε).and (exists_right (F := fun y => 256 * C * U ^ 2 * t ^ 2 * y ^ 2)
    (by fun_prop) κ hε)).and (exists_right (F := fun y => 1024 * C * U ^ 3 * t ^ 4 * y)
    (by fun_prop) κ hε)).and self_mem_nhdsWithin |>.exists
  have hyk : κ < y := hy
  have hy0 : 0 < y := hκ.trans_lt hyk
  set a := √(y / (4 * U)) with ha
  have hd : 0 < y / (4 * U) := by positivity
  have ha0 : 0 < a := Real.sqrt_pos.mpr hd
  have ha2 : a ^ 2 = y / (4 * U) := Real.sq_sqrt hd.le
  have hFa : F a ≤ C * (2 * y) ^ 4 := by
    have h := hF a ha0
    rw [ha2, div_mul_cancel₀ _ (show 4 * U ≠ 0 by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) hC)
  have key (r : ℕ) (c : ℝ) (hc : 0 ≤ c) :
      c * F a / a ^ (2 * r) ≤ c * (C * (2 * y) ^ 4) / (y / (4 * U)) ^ r := by
    rw [pow_mul, ha2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFa hc) (by positivity)
  refine ⟨a, ha0, (le_trans ?_ h1), (le_trans ?_ h2), (le_trans ?_ h3)⟩
  · refine (le_of_eq_of_le (by ring) (key 1 1 zero_le_one)).trans_eq ?_
    field_simp
    ring
  · refine (key 2 (t ^ 2) (sq_nonneg t)).trans_eq ?_
    field_simp
    ring
  · refine (key 3 (t ^ 4) (by positivity)).trans_eq ?_
    field_simp
    ring

/-- All four terms for one pair, with `τ = t ^ 2 * U`. -/
theorem exists_spread {C U t ε κ₀ κ G : ℝ} {E F : ℝ → ℝ} (hC : 1 ≤ C) (hU : 0 < U) (hε : 0 < ε)
    (hκ₀ : 0 ≤ κ₀) (hκ : 0 ≤ κ) (hG : 0 ≤ G) (hk₀ : κ₀ ≤ C * G) (hk : κ ≤ C * (G + t ^ 2 * U))
    (hE : ∀ a, 0 < a → E a ≤ C * (κ₀ + a ^ 2 * (4 * U)) ^ 4)
    (hF : ∀ a, 0 < a → F a ≤ C * (κ + a ^ 2 * (4 * U)) ^ 4) :
    ∃ a : Fin 4 → ℝ, (∀ r, 0 < a r) ∧
      E (a 0) / a 0 ^ 2 + F (a 1) / a 1 ^ 2 + t ^ 2 * F (a 2) / a 2 ^ 4 +
        t ^ 4 * F (a 3) / a 3 ^ 6 ≤
      2048 * C ^ 4 * U * (G ^ 3 + t ^ 2 * U * G ^ 2 + (t ^ 2 * U) ^ 2 * G +
        (t ^ 2 * U) ^ 2 * κ) + ε := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨a, ha, ha1, -, -⟩ := exists_lateral (t := 0) hC0 hU (show 0 < ε / 4 by positivity) hκ₀ hE
  obtain ⟨b, hb, hb1, hb2, hb3⟩ := exists_lateral (t := t) hC0 hU (show 0 < ε / 4 by positivity)
    hκ hF
  set τ := t ^ 2 * U with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have p1 : 0 ≤ τ * G ^ 2 := by positivity
  have p2 : 0 ≤ τ ^ 2 * G := by positivity
  have p3 : 0 ≤ τ ^ 2 * κ := by positivity
  have p4 : 0 ≤ G ^ 3 := by positivity
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
  have hC3 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have hC13 : C ≤ C ^ 3 := hC2.trans hC3
  have hsq : κ ^ 2 ≤ C * (G + τ) * κ := by rw [sq]; exact mul_le_mul_of_nonneg_right hk hκ
  have hGκ : G * κ ≤ C * (G ^ 2 + τ * G) :=
    (mul_le_mul_of_nonneg_left hk hG).trans_eq (by ring)
  have e0 : κ₀ ^ 3 ≤ C ^ 3 * G ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hκ₀ hk₀ 3
  have e1 : κ ^ 3 ≤ C ^ 3 * (2 * (G ^ 3 + τ * G ^ 2 + τ ^ 2 * κ)) := by
    calc κ ^ 3 = κ * κ ^ 2 := by ring
      _ ≤ κ * (C * (G + τ)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ hk 2) hκ
      _ ≤ κ * (C ^ 2 * (2 * (G ^ 2 + τ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hκ
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (G - τ)]) (sq_nonneg C)
      _ = C ^ 2 * (2 * (G * (G * κ))) + C ^ 2 * (2 * (τ ^ 2 * κ)) := by ring
      _ ≤ C ^ 2 * (2 * (G * (C * (G ^ 2 + τ * G)))) + C ^ 3 * (2 * (τ ^ 2 * κ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hGκ hG) zero_le_two) (sq_nonneg C))
            (mul_le_mul_of_nonneg_right hC3 (by positivity))
      _ = _ := by ring
  have e2 : τ * κ ^ 2 ≤ C ^ 3 * (τ * G ^ 2 + τ ^ 2 * G * 2 + τ ^ 2 * κ) := by
    calc τ * κ ^ 2 ≤ τ * (C * (G + τ) * κ) := mul_le_mul_of_nonneg_left hsq hτ0
      _ = C * (τ * (G * κ)) + C * (τ ^ 2 * κ) := by ring
      _ ≤ C * (τ * (C * (G ^ 2 + τ * G))) + C ^ 2 * (τ ^ 2 * κ) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGκ hτ0) hC0)
            (mul_le_mul_of_nonneg_right hC2 p3)
      _ = C ^ 2 * (τ * G ^ 2 + τ ^ 2 * G + τ ^ 2 * κ) := by ring
      _ ≤ _ := mul_le_mul hC3 (by linarith) (by positivity) (by positivity)
  have e3 : τ ^ 2 * κ ≤ C ^ 3 * (τ ^ 2 * κ) :=
    le_mul_of_one_le_left p3 (one_le_pow₀ hC)
  have hCU : 0 ≤ C * U := by positivity
  refine ⟨![a, b, b, b], fun r => by fin_cases r <;> assumption, ?_⟩
  change E a / a ^ 2 + F b / b ^ 2 + t ^ 2 * F b / b ^ 4 + t ^ 4 * F b / b ^ 6 ≤ _
  have s0 := mul_le_mul_of_nonneg_left e0 hCU
  have s1 := mul_le_mul_of_nonneg_left e1 hCU
  have s2 := mul_le_mul_of_nonneg_left e2 hCU
  have s3 := mul_le_mul_of_nonneg_left e3 hCU
  have r2 : 256 * C * U ^ 2 * t ^ 2 * κ ^ 2 = 256 * (C * U * (τ * κ ^ 2)) := by rw [hτ]; ring
  have r3 : 1024 * C * U ^ 3 * t ^ 4 * κ = 1024 * (C * U * (τ ^ 2 * κ)) := by rw [hτ]; ring
  rw [r2] at hb2
  rw [r3] at hb3
  have h4 : 0 ≤ C * U * C ^ 3 := by positivity
  have t1 := mul_nonneg h4 p1
  have t2 := mul_nonneg h4 p2
  have t3 := mul_nonneg h4 p3
  have t4 := mul_nonneg h4 p4
  have hfin : 64 * (C * U * (C ^ 3 * G ^ 3)) +
      64 * (C * U * (C ^ 3 * (2 * (G ^ 3 + τ * G ^ 2 + τ ^ 2 * κ)))) +
      256 * (C * U * (C ^ 3 * (τ * G ^ 2 + τ ^ 2 * G * 2 + τ ^ 2 * κ))) +
      1024 * (C * U * (C ^ 3 * (τ ^ 2 * κ))) ≤
      2048 * C ^ 4 * U * (G ^ 3 + τ * G ^ 2 + τ ^ 2 * G + τ ^ 2 * κ) := by
    linarith
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
