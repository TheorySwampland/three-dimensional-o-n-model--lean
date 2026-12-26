module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Record.Ordinary
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every tilt below the ordinary mass slope admits a record within a
bounded number of dyadic steps. At each starting radius the same mass
estimate also controls all smaller integer radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Critical.Interaction NonGaussian Scaling Scaling.Collision QFTInfra.Foundation

/-- Maximize the tilted sequence up to the end of a fixed block. A
maximizer before the block would violate the lower increment bound. -/
theorem Log.Approx.near_record {u : ℕ → ℝ} {p q : ℝ} (h : Approx u p) (hq : q < p) :
    ∃ K : ℕ, ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j ≤ i + K ∧ Budget.IsRecord u q j := by
  have he := half_pos (sub_pos.mpr hq)
  obtain ⟨D,_,hd⟩ := h _ he
  obtain ⟨K,hK⟩ := exists_nat_gt (D / ((p - q) / 2))
  refine ⟨K,fun i => ?_⟩
  obtain ⟨j,_,hj,hr,hu⟩ := (Budget.record_zero u q).select (Nat.zero_le (i + K))
  have hb : (p - q) / 2 * ((↑(i + K) : ℝ) - j) ≤ D := by
    linarith only [hu,(abs_le.mp (hd j (i + K) hj)).1]
  have ht := lt_of_mul_lt_mul_left (hb.trans_lt ((div_lt_iff₀' he).mp hK)) he.le
  rw [Nat.cast_add] at ht
  exact ⟨j,Nat.cast_le (α := ℝ) |>.mp (by linarith only [ht]),hj,hr⟩

namespace Magnetic

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem mass (h : Magnetic ν S z μ Δ) : Log.Approx (Growth.History.mass ν) (3 - 2 * Δ) :=
  fun _ hε => Fusion.ordinary_bounds_at h.toRegular h.grid hε

theorem ordinary (h : Magnetic ν S z μ Δ) {p : ℝ} (hp : 0 < p) (hl : p < 3 - 2 * Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, Charge.Regular (boxSum ν) p C (2 ^ i) := by
  obtain ⟨D,hD,hd⟩ := h.mass _ (sub_pos.mpr hl)
  refine ⟨(2 : ℝ) ^ (D + p),Real.one_le_rpow one_le_two (by positivity),fun i => ?_⟩
  apply Qualification.regular_of_log (Threshold.boxSum_pos h.free) (Threshold.boxSum_mono h.free) hp.le
  intro j hj
  change Growth.History.mass ν j - Growth.History.mass ν i ≤ _
  linarith only [(abs_le.mp (hd j i hj)).1]

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
