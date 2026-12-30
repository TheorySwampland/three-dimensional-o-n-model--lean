module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Net
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The hull weight and the distance from the hull are bounded by powers
of the inverse width and of the cutoff, and one exponential of the number
of signals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical Filter MeasureTheory
open Slice
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law

variable {W : Grid.Window} {k : ℕ}

/-- The dimension and the cutoff in one power. -/
private theorem sizes (hk : 1 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M) :
    1 ≤ Grid.dimension (Grid.Net.Index k M) ∧
      Grid.dimension (Grid.Net.Index k M) ≤ Grid.Net.capacity k * M^3 ∧
      (Fintype.card (Grid.Net.Index k M × Fin 2) : ℝ) ≤ Grid.Net.capacity k * M^3 := by
  have h := Grid.Net.channels hk hM
  refine ⟨Grid.one_le_dimension _,h,le_trans ?_ h⟩
  unfold Grid.dimension
  exact le_add_of_nonneg_left zero_le_one

theorem weight_le (hk : 1 ≤ (k:ℝ)) {M Y : ℝ} (hM : 1 ≤ M) (hY : 1 ≤ Y) (ε : Spacing)
    (hε : ε.val⁻¹ = Y) :
    let P := Grid.Net.capacity k * M^3
    let m := Posterior.mixedCost (Signal.rate (cap W k)) (max 2 (cap W k))
    let q := cost (Signal.rate (cap W k)) (max 2 (cap W k))
    weight W k M Y ε ≤ ((k:ℝ)^3 * (2*6^3*360*(8*m) + 2*6^3*360*q)) * (Y^9 * P^8 * Real.exp (P * Real.log (2*Y))) := by
  intro P m q
  obtain ⟨h₁,h₂,h₃⟩ := sizes hk hM
  have hc := Signal.rate_pos (cap W k)
  have hB : 1 ≤ max 2 (cap W k) := one_le_two.trans (le_max_left ..)
  have hm : 0 < m := Posterior.mixedCost_pos hc hB
  have hq : 0 < q := cost_pos hc hB
  let d := Grid.dimension (Grid.Net.Index k M)
  let N := Fintype.card (Grid.Net.Index k M × Fin 2)
  have hP : 1 ≤ P := h₁.trans h₂
  have hd : 0 < d := zero_lt_one.trans_le h₁
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hMP : M^3 ≤ P := le_mul_of_one_le_left (by positivity) (by unfold Grid.Net.capacity; linarith only [show 0 ≤ 2*(203*(k:ℝ))^3 by positivity])
  have hlog : 0 ≤ Real.log (2*Y) := Real.log_nonneg (by linarith only [hY])
  have hpow : (2*Y)^N ≤ Real.exp (P * Real.log (2*Y)) := by
    rw [← Real.exp_log (show 0 < 2*Y by positivity),← Real.exp_natCast_mul,Real.exp_le_exp,Real.log_exp]
    exact mul_le_mul_of_nonneg_right h₃ hlog
  have hexp : 1 ≤ Real.exp (P * Real.log (2*Y)) := Real.one_le_exp (mul_nonneg (by linarith only [hP]) hlog)
  let e := Real.exp (P * Real.log (2*Y))
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have ht : tuples (Grid.Net.Index k M) M 360 ≤ 6^3*360*P^4 := by
    change d^3 * (6^3 * (360*M^3)) ≤ _
    calc
      _ ≤ P^3 * (6^3 * (360*P)) := by gcongr
      _ = _ := by ring
  have hb : bulk (Grid.Net.Index k M) (Signal.rate (cap W k)) (max 2 (cap W k)) Y ≤ m * (2*P*Y^2)^3 * e := by
    change m * (2*d*Y^2)^3 * (2*Y)^N ≤ _
    gcongr
  have hl : layerCost (Grid.Net.Index k M) (Signal.rate (cap W k)) (max 2 (cap W k)) M 360 ≤ 6^3*360*q*P^8 := by
    change d^3 * (6^3 * ((360*M^3) * (q*d^4))) ≤ _
    calc
      _ ≤ P^3 * (6^3 * ((360*P) * (q*P^4))) := by gcongr
      _ = _ := by ring
  have hbn : 0 ≤ bulk (Grid.Net.Index k M) (Signal.rate (cap W k)) (max 2 (cap W k)) Y := by
    change 0 ≤ m * (2*d*Y^2)^3 * (2*Y)^N
    positivity
  change (k:ℝ)^3 * ε.val⁻¹^3 * (2 * (tuples _ M 360 * bulk _ _ _ Y) + 2 * layerCost _ _ _ M 360) ≤ _
  rw [hε]
  calc
    _ ≤ (k:ℝ)^3 * Y^3 * (2 * ((6^3*360*P^4) * (m * (2*P*Y^2)^3 * e)) + 2 * (6^3*360*q*P^8)) := by gcongr
    _ = (k:ℝ)^3 * (2*6^3*360*(8*m) * (Y^9 * P^7 * e) + 2*6^3*360*q * (Y^3 * P^8)) := by ring
    _ ≤ (k:ℝ)^3 * (2*6^3*360*(8*m) * (Y^9 * P^8 * e) + 2*6^3*360*q * (Y^9 * P^8 * e)) := by
      have h₄ : Y^3 * P^8 ≤ Y^9 * P^8 * e := by
        have : Y^3 * P^8 ≤ Y^9 * P^8 := by gcongr; norm_num
        exact this.trans (le_mul_of_one_le_right (by positivity) hexp)
      have h₅ : P^7 ≤ P^8 := pow_le_pow_right₀ hP (by norm_num)
      gcongr
    _ = _ := by ring

theorem excess_le (hk : 1 ≤ (k:ℝ)) {M Y : ℝ} (hM : 1 ≤ M) (hY : 1 ≤ Y) (ε : Spacing)
    (hε : ε.val⁻¹ = Y) :
    let P := Grid.Net.capacity k * M^3
    let m := Posterior.mixedCost (Signal.rate (cap W k)) (max 2 (cap W k))
    let s := √(Posterior.momentCost (Signal.rate (cap W k)) (max 2 (cap W k)) 24)
    0 ≤ excess W k M Y ε ∧ excess W k M Y ε ≤
      ((k:ℝ)^3 * (2*6^3*360*(5^6*m*(1+s+Grid.noiseMoment)))) * (P^11 * Y⁻¹^3) := by
  intro P m s
  obtain ⟨h₁,h₂,h₃⟩ := sizes hk hM
  have hc := Signal.rate_pos (cap W k)
  have hB : 1 ≤ max 2 (cap W k) := one_le_two.trans (le_max_left ..)
  have hm : 0 < m := Posterior.mixedCost_pos hc hB
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hno := Grid.noiseMoment_nonneg
  let d := Grid.dimension (Grid.Net.Index k M)
  let N : ℝ := Fintype.card (Grid.Net.Index k M × Fin 2)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hP : 1 ≤ P := h₁.trans h₂
  have hd : 0 < d := zero_lt_one.trans_le h₁
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hMP : M^3 ≤ P := le_mul_of_one_le_left (by positivity) (by unfold Grid.Net.capacity; linarith only [show 0 ≤ 2*(203*(k:ℝ))^3 by positivity])
  have ht : tuples (Grid.Net.Index k M) M 360 ≤ 6^3*360*P^4 := by
    change d^3 * (6^3 * (360*M^3)) ≤ _
    calc
      _ ≤ P^3 * (6^3 * (360*P)) := by gcongr
      _ = _ := by ring
  have hw : waste (Grid.Net.Index k M) (Signal.rate (cap W k)) (max 2 (cap W k)) ≤
      5^6*m*(1+s+Grid.noiseMoment)*P^7 := by
    change m * (5*d)^6 * (1 + N*s + N*Grid.noiseMoment) ≤ _
    calc
      _ ≤ m * (5*P)^6 * (P + P*s + P*Grid.noiseMoment) := by gcongr
      _ = _ := by ring
  have hw₀ : 0 ≤ waste (Grid.Net.Index k M) (Signal.rate (cap W k)) (max 2 (cap W k)) := by
    change 0 ≤ m * (5*d)^6 * (1 + N*s + N*Grid.noiseMoment)
    positivity
  have ht₀ : 0 ≤ tuples (Grid.Net.Index k M) M 360 := by
    change 0 ≤ d^3 * (6^3 * (360*M^3))
    positivity
  change 0 ≤ (k:ℝ)^3 * ε.val⁻¹^3 * (2 * (tuples _ M 360 * (Y⁻¹^6 * waste _ _ _))) ∧
    (k:ℝ)^3 * ε.val⁻¹^3 * (2 * (tuples _ M 360 * (Y⁻¹^6 * waste _ _ _))) ≤ _
  rw [hε]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (k:ℝ)^3 * Y^3 * (2 * ((6^3*360*P^4) * (Y⁻¹^6 * (5^6*m*(1+s+Grid.noiseMoment)*P^7)))) := by gcongr
    _ = _ := by field_simp

theorem weight_nonneg {M Y : ℝ} (hM : 1 ≤ M) (hY : 1 ≤ Y) (ε : Spacing) :
    0 ≤ weight W k M Y ε := by
  have hc := Signal.rate_pos (cap W k)
  have hB : 1 ≤ max 2 (cap W k) := one_le_two.trans (le_max_left ..)
  have h₁ := Posterior.mixedCost_pos hc hB
  have h₂ := layerCost_nonneg (Grid.Net.Index k M) hc hB (zero_le_one.trans hM) (by norm_num : (0:ℝ) ≤ 360)
  have h₃ := Grid.dimension_pos (Grid.Net.Index k M)
  have h₄ := Sensor.intensity_nonneg k ε
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  unfold weight tuples bulk
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
