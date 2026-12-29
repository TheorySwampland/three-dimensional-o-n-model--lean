module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash
import Mathlib.Tactic.NormNum

/-! Washing bounds at the thresholds used by the finite reading history. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset
open Meet (Pair contrast)
open Meet.Sparse (Observation)
open scoped Classical

theorem badMass_antitone (P : Pair) : Antitone (badMass P) := by
  intro u v huv
  unfold badMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨hx, htail⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, huv.trans_lt htail⟩
  · intro x hx _
    have hx' := (mem_filter.mp hx).1
    exact div_nonneg (add_nonneg (P.left x hx') (P.right x hx')) zero_le_two

theorem wash_history {P T : Pair} {Z : P.Ω → ℝ} {W : T.Ω → ℝ}
    (ho : Observation P T Z W) {d τ₀ τ : ℝ} {M : ℕ}
    (hd : 0 < d) (hd' : d ≤ 1) (hτ₀ : τ₀ ≤ 1 / 4)
    (hsmall : d ^ (τ₀ / 2) ≤ 1 / 2) (hτ : 6 * τ ≤ τ₀ / 4) (hM : 1 ≤ M)
    (hb : badMass P (d ^ τ₀) ≤ d ^ (2 * (2 * M))) :
    badMass T ((d ^ 2) ^ (6 * τ)) ≤ (d ^ 2) ^ M := by
  have hthreshold : d ^ (τ₀ / 2) ≤ (d ^ 2) ^ (6 * τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
    apply Real.rpow_le_rpow_of_exponent_ge hd hd'
    linarith only [hτ]
  rw [← pow_mul]
  exact (badMass_antitone T hthreshold).trans
    (wash_observation ho hd hd' hτ₀ hsmall (by omega) hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
