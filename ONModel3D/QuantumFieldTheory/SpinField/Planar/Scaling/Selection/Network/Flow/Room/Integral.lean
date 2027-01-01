module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Grow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bulk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound a compact shell by its volume and a bulk integral by the size of the original family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

open MeasureTheory Metric Set
open Volume (Space center dist_center)
open scoped ENNReal

theorem local_volume {f : Point 2 → ℝ} {S : Set (Point 2)} {x : Point 2}
    (hr : 0 < r) (hC : 0 ≤ C) (hL : 0 < L)
    (hs : ∀ y ∈ S, radius (y-x) < L*r)
    (hf : ∀ y ∈ S, ‖f y‖ ≤ C*(r^3)⁻¹) :
    ∫⁻ y, ‖S.indicator f y‖ₑ ≤ ENNReal.ofReal (C * unitVolume * L^3) := by
  let U := ball (center x) (L*r)
  let g := U.indicator (fun _ => ENNReal.ofReal (C*(r^3)⁻¹))
  have hv : ∫⁻ y, g (center y) = ∫⁻ y, g y :=
    (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding g
  refine le_trans (b := ∫⁻ y, g (center y)) (lintegral_mono fun y => ?_) ?_
  · by_cases hy : y ∈ S
    · have hm : center y ∈ U := mem_ball.mpr (by rw [dist_center]; exact hs y hy)
      rw [indicator_of_mem hy,Real.eNorm_eq_ofReal_abs,← Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_ofReal (hf y hy)).trans_eq (indicator_of_mem hm (fun _ => ENNReal.ofReal (C*(r^3)⁻¹))).symm
    rw [indicator_of_notMem hy,eNorm_zero]
    exact zero_le
  rw [hv]
  unfold g U
  rw [
    lintegral_indicator_const measurableSet_ball,
    ← ofReal_measureReal (show volume (ball (center x) (L*r)) ≠ ⊤ from measure_ball_lt_top.ne),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [Volume.ball_volume _ (mul_pos hL hr)]
  exact le_of_eq (congrArg _ (by field_simp))

def bulkFee (B L : ℝ) :=
  3/(gapRate B) + 24*unitVolume*log L + 8*unitVolume

theorem reach_integral (hB : 1 ≤ B) (hw : w.1 ≠ 0) (hL : 1 ≤ L) :
    (∫⁻ y in {y | reach (centers w) (units w) y < L*breadth B w.2},
        ENNReal.ofReal ((reach (centers w) (units w) y)^3)⁻¹) ≤
      ENNReal.ofReal (bulkFee B L * expense B w.2) := by
  have : Nonempty (Fin w.1) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hw)
  let D := breadth B w.2
  have hD : 0 < D := breadth_pos hB _
  have h₁ := le_mul_of_one_le_left hD.le hL
  have h₂ := hD.trans_le h₁
  have hu (i) : 0 < units w i := Item.first_pos _
  refine (bulk_bound hu (measurableSet_lt measurable_reach measurable_const)
    (fun _ h => h)).trans (ENNReal.ofReal_le_ofReal ?_)
  have he : Volume.omega (centers w) (units w) (L*D) ≤ gaps w.2 D + 8*unitVolume*log (L*D/D) :=
    omega_beyond hu (distance_le_breadth B w.2) hD h₁
  rw [mul_div_cancel_right₀ _ hD.ne'] at he
  have hm := mass_large (centers w) (units w) (distance_le_breadth B w.2) h₂ h₁
  have hc : ((L*D)^3)⁻¹ * Volume.mass (centers w) (units w) (L*D) ≤ 8*unitVolume :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by field_simp)
  have hp := gapRate_pos B
  have hg : gapRate B * gaps w.2 D ≤ expense B w.2 := by
    unfold expense
    exact le_add_of_nonneg_left (by positivity)
  have hv : 3 * gaps w.2 D ≤ 3/gapRate B * expense B w.2 :=
    by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (div_nonneg (by norm_num : (0:ℝ) ≤ 3) hp.le))
      exact le_of_eq (by field_simp)
  have hlog := Real.log_nonneg hL
  have hvol := unitVolume_pos
  have ht := le_mul_of_one_le_right
    (by positivity : 0 ≤ 24*unitVolume*log L + 8*unitVolume) (expense_nonneg B w.2)
  unfold D at he hc hv
  unfold bulkFee
  linarith only [he,hc,hv,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
