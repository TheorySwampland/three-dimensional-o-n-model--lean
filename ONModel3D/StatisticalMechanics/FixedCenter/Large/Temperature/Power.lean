module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Uniform
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Energy
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature.Decay

/-! The power bound for two components at zero spontaneous magnetization,
uniform-phase-diagram/ordering/circle.md, lines 39–49. Along one axis the
ratio of the two-point functions without and with field falls from one to one
half, and each step costs one entry of the Gram matrix. A single line of
steps gives the exponent 1/69, smaller than 1/33 in (1) there, which sums
over parallel lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory Filter PhaseDiagram Response
open scoped Topology

section Quotient

variable {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ} (p : Site →+ T)
  {a e : Fin (2:ℕ+)} {h : ℝ}

/-- One step of the ratio. -/
theorem ratio_step (hβ : 0 ≤ β) (ha : e ≠ a) (hh : 0 < h) (hm : 0 < level β p e h) (n : ℕ) :
    let x (n : ℕ) : T := p (n • Pi.single 0 1)
    let Δ := two β p e h (p (Pi.single 0 1)) - two β p e 0 (p (Pi.single 0 1))
    two β p e 0 (x n) / two β p e h (x n) ≤ two β p e 0 (x (n+1)) / two β p e h (x (n+1)) +
      Real.sqrt (2 * Δ) / level β p e h ^ 4 := by
  intro x Δ
  let m := level β p e h
  have hF (y : T) : m^2 ≤ two β p e h y := sq_level_le_two p hβ ha.symm hh y
  have hF0 (y : T) : 0 < two β p e h y := (pow_pos hm 2).trans_le (hF y)
  have hx : x (n+1) - x n = p (Pi.single 0 1) := by
    simp only [x]
    rw [← map_sub, succ_nsmul, add_sub_cancel_left]
  have hg := two_gram p hβ ha hh.le (x n) (x (n+1))
  rw [hx] at hg
  have h1 := Real.le_sqrt_of_sq_le hg
  have h2 : two β p e 0 (x n) / two β p e h (x n) - two β p e 0 (x (n+1)) / two β p e h (x (n+1)) =
      (two β p e h (x (n+1)) * two β p e 0 (x n) - two β p e h (x n) * two β p e 0 (x (n+1))) /
        (two β p e h (x n) * two β p e h (x (n+1))) := by
    rw [div_sub_div _ _ (hF0 _).ne' (hF0 _).ne']
    ring
  have h3 : m^4 ≤ two β p e h (x n) * two β p e h (x (n+1)) := by
    calc
      m^4 = m^2 * m^2 := by ring
      _ ≤ _ := mul_le_mul (hF _) (hF _) (by positivity) (hF0 _).le
  have h4 : two β p e 0 (x n) / two β p e h (x n) - two β p e 0 (x (n+1)) / two β p e h (x (n+1)) ≤
      Real.sqrt (2 * Δ) / m^4 := by
    rw [h2]
    exact div_le_div₀ (Real.sqrt_nonneg _) h1 (pow_pos hm 4) h3
  linarith

/-- The energy difference is at least the eighth power of the magnetization
divided by the square of the number of steps. -/
theorem level_pow_eight_le (hβ : 0 ≤ β) (ha : e ≠ a) (hh : 0 < h) (hm : 0 < level β p e h) {n : ℕ}
    (hn : two β p e 0 (p (n • Pi.single 0 1)) ≤ level β p e h ^ 2 / 2) :
    level β p e h ^ 8 ≤ 8 * n^2 *
      (two β p e h (p (Pi.single 0 1)) - two β p e 0 (p (Pi.single 0 1))) := by
  let m := level β p e h
  let Δ := two β p e h (p (Pi.single 0 1)) - two β p e 0 (p (Pi.single 0 1))
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (two_mono p hβ ha hh.le _)
  let f (n : ℕ) := two β p e 0 (p (n • Pi.single 0 1)) / two β p e h (p (n • Pi.single 0 1))
  have h1 (n : ℕ) : 1 ≤ f n + n * (Real.sqrt (2 * Δ) / m^4) := by
    induction n with
    | zero => simp [f, two_zero]
    | succ n hi =>
      have := ratio_step p hβ ha hh hm n
      change f n ≤ f (n+1) + Real.sqrt (2 * Δ) / m^4 at this
      push_cast
      linarith
  have h2 : f n ≤ 1/2 := by
    have h3 : m^2 ≤ two β p e h (p (n • Pi.single 0 1)) := sq_level_le_two p hβ ha.symm hh _
    have h4 : 0 < two β p e h (p (n • Pi.single 0 1)) := (pow_pos hm 2).trans_le h3
    rw [div_le_iff₀ h4]
    change _ ≤ m^2 / 2 at hn
    linarith
  have h5 : m^4 ≤ 2 * n * Real.sqrt (2 * Δ) := by
    have h6 : 1/2 ≤ n * Real.sqrt (2 * Δ) / m^4 := by
      rw [mul_div_assoc]
      linarith [h1 n]
    rw [le_div_iff₀ (pow_pos hm 4)] at h6
    linarith
  calc
    m^8 = (m^4)^2 := by ring
    _ ≤ (2 * n * Real.sqrt (2 * Δ))^2 := pow_le_pow_left₀ (by positivity) h5 2
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

end Quotient

/-- The exponent 1/69 for two components, from the bound on the energy
fluctuations. -/
theorem dyadicPower_two {r₀ r₁ : ℝ} (hr : 0 < r₀) (hE : EnergyVariance 2 r₀ r₁) :
    DyadicPower 2 r₀ r₁ (1/69) := by
  obtain ⟨C, hC, hv⟩ := hE
  let L := 8 * 1501^2 * 6 * Real.sqrt C
  have hL : 0 < L := by positivity
  let A := L^(2/23:ℝ) + 1
  have hA : 0 < A := by positivity
  refine ⟨A, hA, fun β hβ' hz e h hh h1 => ?_⟩
  have hβ : 0 < β := hr.trans_le hβ'.1
  obtain ⟨a, ha⟩ : ∃ a : Fin (2:ℕ+), e ≠ a := by
    have : Nontrivial (Fin (2:ℕ+)) := Fin.nontrivial_iff_two_le.mpr le_rfl
    obtain ⟨a, ha⟩ := exists_ne e
    exact ⟨a, ha.symm⟩
  let q := A * h^(1/69:ℝ)
  have hq : 0 < q := by positivity
  let n := ⌈1500 / q^2⌉₊
  filter_upwards [eventually_two_le hβ hz e n (δ := q^2/4) (by positivity)] with k hk
  by_contra hc
  let p := dyadicProjection k
  let m := level β p e h
  have hqm : q < m := lt_of_not_ge hc
  have hm : 0 < m := hq.trans hqm
  have hm1 : m ≤ 1 := level_le_one p β e h
  have hqm2 : q^2 ≤ m^2 := pow_le_pow_left₀ hq.le hqm.le 2
  have hn1 : 1500 / q^2 ≤ n := Nat.le_ceil _
  have hn2 : (n:ℝ) ≤ 1501 / q^2 := by
    have h2 : (n:ℝ) < 1500 / q^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : 1 ≤ 1 / q^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pow_le_one₀ (n := 2) hm.le hm1]
    have h4 : 1501 / q^2 = 1500 / q^2 + 1 / q^2 := by ring
    linarith
  have hG : two β p e 0 (p (n • Pi.single 0 1)) ≤ m^2 / 2 := by
    have h2 : 375 / (1 + (n:ℝ)) ≤ q^2 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hn1
      nlinarith only [hn1, sq_nonneg q]
    refine hk.trans ?_
    linarith
  have hlow := level_pow_eight_le p hβ.le ha hh hm hG
  have hup := energy_increase p hβ.le ha.symm hh h1 hC.le fun s hs hs1 => hv β hβ' s hs hs1 k e
  have hd (i : Fin 3) := two_mono p hβ.le ha hh.le (p (Pi.single i 1))
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hup
  have h2 : two β p e h (p (Pi.single 0 1)) - two β p e 0 (p (Pi.single 0 1)) ≤
      6 * (Real.sqrt C * Real.sqrt m) * h^(1/6:ℝ) := by
    rw [← Real.sqrt_mul hC.le]
    linarith [hd 1, hd 2]
  have h3 : m^8 * q^4 ≤ L * Real.sqrt m * h^(1/6:ℝ) := by
    have h4 : (n:ℝ)^2 * q^4 ≤ 1501^2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 2
      calc
        _ ≤ (1501 / q^2)^2 * q^4 := by gcongr
        _ = _ := by field_simp
    calc
      m^8 * q^4 ≤ 8 * n^2 * (6 * (Real.sqrt C * Real.sqrt m) * h^(1/6:ℝ)) * q^4 := by
        refine mul_le_mul_of_nonneg_right (hlow.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * (n^2 * q^4) * (6 * (Real.sqrt C * Real.sqrt m) * h^(1/6:ℝ)) := by ring
      _ ≤ 8 * 1501^2 * (6 * (Real.sqrt C * Real.sqrt m) * h^(1/6:ℝ)) := by gcongr
      _ = _ := by
        simp only [L]
        ring
  have h5 : q^(23/2:ℝ) ≤ L * h^(1/6:ℝ) := by
    have h6 : m^8 = m^(15/2:ℝ) * Real.sqrt m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm, ← Real.rpow_natCast]
      norm_num
    have h7 : m^(15/2:ℝ) * q^4 ≤ L * h^(1/6:ℝ) := by
      refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr hm)
      rw [h6] at h3
      linarith
    calc
      q^(23/2:ℝ) = q^(15/2:ℝ) * q^4 := by
        rw [← Real.rpow_natCast q 4, ← Real.rpow_add hq]
        norm_num
      _ ≤ m^(15/2:ℝ) * q^4 := by gcongr
      _ ≤ _ := h7
  have h8 : q ≤ L^(2/23:ℝ) * h^(1/69:ℝ) := by
    have h9 := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0:ℝ) ≤ 2/23)
    rw [← Real.rpow_mul hq.le, Real.mul_rpow hL.le (by positivity), ← Real.rpow_mul hh.le] at h9
    norm_num at h9 ⊢
    exact h9
  have h10 : 0 < h^(1/69:ℝ) := by positivity
  have h11 : q = L^(2/23:ℝ) * h^(1/69:ℝ) + h^(1/69:ℝ) := by
    simp only [q, A]
    ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
