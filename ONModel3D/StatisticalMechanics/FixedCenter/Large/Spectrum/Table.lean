module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Choose

/-! The mean cube form of one alternating table is bounded by the curvature
of the transverse wave, center/frequency.md, lines 64–124. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter PhaseDiagram
open Angle (core inner cubeForm prediction)
open Fold (alternating period)
open scoped Matrix

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {m d l k₀ q : ℕ}

theorem coarse_le {w L L' K : ℕ} {ρ : ℝ} (hm : 0 < m) (hw : w ≤ m) (hl : 0 < l) (hL : l ≤ L)
    (hL' : l ≤ L') (hK : l ≤ K) (hρ : 0 ≤ ρ) :
    ((m:ℝ)^3)⁻¹ * coarse w q L L' K ρ ≤ q * (24 / l + 8 / m) + (2 * Real.sqrt ρ + ρ) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hw' : (w:ℝ) ≤ m := Nat.cast_le.mpr hw
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have hi {x : ℕ} (h : l ≤ x) : (1:ℝ) / x ≤ 1 / l := one_div_le_one_div_of_le hl' (Nat.cast_le.mpr h)
  have h3 : (w:ℝ)^3 ≤ m^3 := pow_le_pow_left₀ hw0 hw' 3
  have h2 : (w:ℝ)^2 ≤ m^2 := pow_le_pow_left₀ hw0 hw' 2
  have hs := Real.sqrt_nonneg ρ
  rw [inv_mul_le_iff₀ (by positivity)]
  have e1 : (1:ℝ) / K + 1 / L + 1 / L' ≤ 3 / l := by
    have h4 := add_le_add (add_le_add (hi hK) (hi hL)) (hi hL')
    refine h4.trans_eq ?_
    ring
  have e2 : 8 * (w:ℝ)^3 * (1 / K + 1 / L + 1 / L') ≤ 8 * m^3 * (3 / l) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) e1 (by positivity) (by positivity)
  have e3 : (w:ℝ)^3 * (2 * Real.sqrt ρ + ρ) ≤ m^3 * (2 * Real.sqrt ρ + ρ) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have e4 := mul_le_mul_of_nonneg_left (add_le_add e2 (mul_le_mul_of_nonneg_left h2
    (show (0:ℝ) ≤ 8 by norm_num))) (Nat.cast_nonneg (α := ℝ) q)
  have e5 : (m:ℝ)^3 * (q * (24 / l + 8 / m) + (2 * Real.sqrt ρ + ρ)) =
      q * (8 * m^3 * (3 / l) + 8 * m^2) + m^3 * (2 * Real.sqrt ρ + ρ) := by
    field_simp
    ring
  rw [e5,coarse]
  exact add_le_add e4 e3

theorem exists_table (hn : Nonnegative β i j) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (h : i ≠ j) (hd : 1 ≤ d) (hdm : 4 * d ≤ m) (hq : 2 ≤ q) (hl : 0 < l) (hlk : 8 * l ≤ k₀)
    (hw : m - 2 * d + 1 ≤ l^2)
    (hb : ∀ v, v ⬝ᵥ (prediction N β h m d hd *ᵥ v) ≤ β * (v ⬝ᵥ v)) :
    ∃ L L' K : ℕ, 0 < L ∧ 0 < L' ∧ 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℕ × ℕ in atTop,
      average (period L L' K) (cubeForm N β h m d hd (alternating L L' K)) ≤
        stiffness β i j (side z.1) (side z.2) q +
          β * (q * (24 / l + 8 / m) + (2 * Real.sqrt (8 * (l / k₀) + 8 * (l / m)) +
            (8 * (l / k₀) + 8 * (l / m)))) +
          7890075648 * (((m:ℝ)^3)⁻¹ * (k₀ * l^2 * (1 + Real.log (2 * l)) *
            (prediction N β h m d hd).trace)) + 32 * β * (l / k₀) + ε := by
  obtain ⟨L,hL,L',hL',K,hK,hp⟩ := exists_periods hβ.le hl hlk hw (by omega : 2 * d ≤ m)
    (Angle.prediction_posSemidef h hd) hb
  obtain ⟨hL1,hL2⟩ := Finset.mem_Ico.mp hL
  obtain ⟨hL1',_⟩ := Finset.mem_Ico.mp hL'
  obtain ⟨hK1,_⟩ := Finset.mem_Ico.mp hK
  have hL0 : 0 < L := by omega
  have hL0' : 0 < L' := by omega
  have hK0 : 0 < K := by omega
  refine ⟨L,L',K,hL0,hL0',hK0,fun ε hε => ?_⟩
  let w := width m d
  have hwd : w = m - 2 * d := rfl
  have hm0 : 0 < m := by omega
  have hw0 : 0 < w := by omega
  have hwm : w ≤ m := by omega
  have hmw : m ≤ 2 * w := by omega
  have hP0 : 0 < period L L' K := Fold.period_pos hL0 hL0' hK0
  have rm : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have rw0 : (0:ℝ) < w := Nat.cast_pos.mpr hw0
  have rl : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have rk : (0:ℝ) < k₀ := Nat.cast_pos.mpr (by omega)
  have rwm : (w:ℝ) ≤ m := Nat.cast_le.mpr hwm
  have rmw : (m:ℝ) ≤ 2 * w := by exact_mod_cast hmw
  have rL : (L:ℝ) ≤ 2 * l := by exact_mod_cast hL2.le
  let ρ : ℝ := 8 * (l / k₀) + 8 * (l / m)
  have hρ : 0 < ρ := by positivity
  have hr : L * (4 * (w:ℝ)^3 / K + 2 * (w:ℝ)^2) ≤ ρ * (w:ℝ)^3 := by
    have h1 : (L:ℝ) / K ≤ 2 * l / k₀ :=
      div_le_div₀ (by positivity) rL rk (Nat.cast_le.mpr hK1)
    have h2 : (L:ℝ) * (4 * (w:ℝ)^3 / K) ≤ 8 * (l / k₀) * (w:ℝ)^3 := by
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 4 * (w:ℝ)^3 by positivity)
      calc (L:ℝ) * (4 * (w:ℝ)^3 / K) = 4 * (w:ℝ)^3 * (L / K) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h3 : (L:ℝ) * (2 * (w:ℝ)^2) ≤ 8 * (l / m) * (w:ℝ)^3 := by
      calc (L:ℝ) * (2 * (w:ℝ)^2) ≤ 2 * l * (2 * (w:ℝ)^2) :=
            mul_le_mul_of_nonneg_right rL (by positivity)
        _ = 4 * (l / m) * (w:ℝ)^2 * m := by field_simp; ring
        _ ≤ 4 * (l / m) * (w:ℝ)^2 * (2 * w) := mul_le_mul_of_nonneg_left rmw (by positivity)
        _ = _ := by ring
    rw [mul_add]
    simp only [ρ]
    linarith only [h2,h3]
  have hv := average_view (m := m) (d := d) hn hβ hz h hP0 hK0 hL0 hL0' (dvd_refl _) hq hρ hr hε
  have hp' := hp _ hP0 (dvd_refl _)
  filter_upwards [hv] with z hz'
  let S := stiffness β i j (side z.1) (side z.2) q
  have hS : 0 ≤ S := div_nonneg (hn z _) (by positivity)
  rw [average_cubeForm h hd]
  have hi : 0 < ((m:ℝ)^3)⁻¹ := by positivity
  have hu : ((m:ℝ)^3)⁻¹ * (w:ℝ)^3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact pow_le_pow_left₀ rw0.le rwm 3
  have hi1 : ((m:ℝ)^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hm0))
  have hc := coarse_le (q := q) (K := K) (L := L) (L' := L') hm0 hwm hl hL1 hL1' (by omega) hρ.le
  refine (mul_le_mul_of_nonneg_left (add_le_add hz' hp') hi.le).trans ?_
  have g1 := mul_le_mul_of_nonneg_left hu hS
  have g2 := mul_le_mul_of_nonneg_left hc hβ.le
  have g3 := mul_le_mul_of_nonneg_left hu (show 0 ≤ 32 * β * (l / k₀) by positivity)
  have g4 := mul_le_mul_of_nonneg_right hi1 hε.le
  change ((m:ℝ)^3)⁻¹ * (S * (w:ℝ)^3 + β * coarse w q L L' K ρ + ε +
    (7890075648 * k₀ * l^2 * (1 + Real.log (2 * l)) * (prediction N β h m d hd).trace +
      32 * β * (w:ℝ)^3 * (l / k₀))) ≤ S + β * (q * (24 / l + 8 / m) + (2 * Real.sqrt ρ + ρ)) + _ +
        _ + ε
  linear_combination g1 + g2 + g3 + g4

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
