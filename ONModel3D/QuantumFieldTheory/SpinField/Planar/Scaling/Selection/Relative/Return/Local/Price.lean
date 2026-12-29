module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Start annular prediction as soon as the entire cylinder fits
inside the omitted cell. Its polynomial cost is independent of the
chosen integer moment. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local

open Critical Reference Meet Meet.Reading MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Insertion.Radial (band_gap)
open Packet Packet.Field
open Packet.Field.Annulus (Gap fraction)
open LocalTest (regular reverse regular_moment step_moment)
open scoped ENNReal

theorem physical_gap {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) :
    ∃ α ≤ (4:ℝ), Gap s α := by
  obtain ⟨α,ha,hb,he⟩ := band_gap s.geometry.conformal s.geometry.bounded
    (by norm_num : (3:ℝ) < 4) (s.finite 4)
  exact ⟨α,hb,ha,he⟩

theorem price {m : ℕ} {α : ℝ} (hw : 1 < (width m:ℝ))
    (hb : α ≤ 4) :
    ∃ K ≥ (0:ℝ), ∀ n : ℕ, ∃ j : ℕ,
      16 * ((n:ℝ)+1) < (width m:ℝ)^(j+1) ∧
      1 ≤ K * ((fraction m).val^α)^(j+2) * Orbit.weight 4 n := by
  let b := (width m:ℝ)
  have h : 1 < b := hw
  have ho := zero_lt_one.trans h
  let D := 16*b^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D^4,by positivity,fun n => ?_⟩
  obtain ⟨j,hj,hu⟩ := exists_nat_pow_near
    (show 1 ≤ 16*((n:ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) n]) h
  refine ⟨j,hu,?_⟩
  have hx : (b^4)⁻¹ ≤ (fraction m).val^α := by
    change (b^4)⁻¹ ≤ b⁻¹^α
    rw [Real.inv_rpow ho.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ho α)
      ((Real.rpow_le_rpow_of_exponent_le h.le hb).trans_eq (Real.rpow_ofNat b 4))
  have hy : b^(j+2) ≤ D*((n:ℝ)+1) := by
    rw [pow_add]
    refine (mul_le_mul_of_nonneg_right hj (sq_nonneg b)).trans_eq ?_
    unfold D
    ring
  have hq : 1 ≤ (D*((n:ℝ)+1))^4 * ((b^4)⁻¹)^(j+2) := by
    rw [inv_pow,← pow_mul,Nat.mul_comm 4,pow_mul,← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hy _)
  refine (hq.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hx (j+2)) (by positivity))).trans_eq ?_
  rw [mul_pow,Orbit.weight]
  ring

theorem early {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Orbit.Estimates hk) {p : ℕ} (hp : 1 ≤ p) (x : regular hk) (t : ℕ) :
    lpNorm (((reverse e)^t) x).val p q.toMeasure ≤ lpNorm x.val p q.toMeasure := by
  induction t with
  | zero => rw [pow_zero,one_apply_eq_self]
  | succ t ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (ENNReal.toReal_mono (regular_moment (((reverse e)^t) x) p).ne
      (step_moment hk _ p hp)).trans ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local
end
