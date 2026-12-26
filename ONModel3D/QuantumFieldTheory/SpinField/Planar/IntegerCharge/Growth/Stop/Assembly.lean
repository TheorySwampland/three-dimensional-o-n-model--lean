module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower
import Mathlib.Tactic.FieldSimp

/-! Combine the boundary and interior estimates on the six faces.
The reflection lower bound uses the same prefix as both upper bounds,
so the inner radius may still be chosen independently. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open NonGaussian Bridge.Prediction

theorem of_estimates {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (hs : Split ν) (hb : Boundary ν) (hi : Interior ν) : Growth.FoldBound ν := by
  obtain ⟨C, D, hC, hD, hs⟩ := hs
  obtain ⟨U, hU, hb⟩ := hb
  obtain ⟨V, hV, hi⟩ := hi
  obtain ⟨c, hc, hlower⟩ := axial_lower hν
  refine ⟨6 * (C * U + D * V) / c, by positivity, ?_⟩
  intro R hR l hl hlR
  let P := prefixMaximum ν R
  let L := (R : ℝ) ^ (3 / 2 : ℝ)
  let a := P ^ 3 / L * Real.sqrt ((l : ℝ) / R)
  let b := P ^ 2 * Real.sqrt ((R : ℝ) / l) * Qualification.amplitude ν l
  have hp : 0 < P := zero_lt_one.trans_le (one_le_prefixMaximum hν (by omega))
  have hL : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hnonneg : 0 ≤ b := mul_nonneg
    (mul_nonneg (sq_nonneg P) (Real.sqrt_nonneg _)) (Qualification.amplitude_pos hν _).le
  have hface (e : Side) : C * shallow ν R l e + D * deep ν R l e ≤
      (C * U + D * V) * (a + b) := by
    have he : shallow ν R l e ≤ U * a := (hb R hR l hl hlR e).trans_eq (by unfold a P L; ring)
    rw [add_mul, mul_assoc C, mul_assoc D]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg) hU.le)) hC.le)
      (mul_le_mul_of_nonneg_left (hi R hR l hl hlR e) hD.le)
  have hu := (hs R hR l hl hlR).trans (Finset.sum_le_sum (s := Finset.univ) (fun e _ => hface e))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Side = 6 by decide,
    Nat.cast_ofNat] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
  refine (hlower R hR).trans ((mul_le_mul_of_nonneg_left hu (mul_pos hp hL).le).trans_eq ?_)
  change P * L * (6 * ((C * U + D * V) * (a + b))) =
    6 * (C * U + D * V) * (P ^ 4 * Real.sqrt ((l : ℝ) / R) +
      P ^ 3 * L * Real.sqrt ((R : ℝ) / l) * Qualification.amplitude ν l)
  unfold a b
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
