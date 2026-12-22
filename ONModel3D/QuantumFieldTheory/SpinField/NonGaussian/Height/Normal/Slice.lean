module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Sector

/-! Averaging translations of one row over the unit ball is Fubini
in the chosen three coordinates. This avoids any conditioning on
a value coordinate of small marginal density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open Wave MeasureTheory Set Metric
open Angle (Direction sector area unitVolume unitVolume_pos)
open scoped ENNReal

def rowCost := rows.real (closedBall (0:Table) 3) / unitVolume

theorem rowCost_pos : 0 < rowCost := by
  exact div_pos (ENNReal.toReal_pos (measure_closedBall_pos rows 0 (by norm_num : (0:ℝ)<3)).ne'
    measure_closedBall_lt_top.ne) unitVolume_pos

theorem row_average (k : Fin 3) {S : Set Table} (hs : MeasurableSet S)
    (hb : S ⊆ closedBall (0:Table) 2) {Y : ℝ≥0∞}
    (h : ∀ D, volume ((fun v => D + row k v) ⁻¹' S) ≤ Y) :
    rows S ≤ ENNReal.ofReal rowCost * Y := by
  let B := ball (0:Space) 1
  let T := closedBall (0:Table) 3
  let E := (B ×ˢ T) ∩ (fun p : Space × Table => p.2 + row k p.1) ⁻¹' S
  have he : MeasurableSet E := (measurableSet_ball.prod measurableSet_closedBall).inter
    (hs.preimage (continuous_snd.add ((continuous_row k).comp continuous_fst)).measurable)
  have hl : rows S * volume B ≤ (volume.prod rows) E := by
    rw [Measure.prod_apply he,← setLIntegral_const B,← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ B
    · rw [indicator_of_mem hv,← measure_preimage_add_right rows (row k v) S]
      refine measure_mono fun D hd => ⟨⟨hv,?_⟩,hd⟩
      have ht := mem_closedBall.mp (hb hd)
      have hu := mem_ball.mp hv
      rw [dist_zero_right] at ht hu
      rw [show T = closedBall (0:Table) 3 from rfl,mem_closedBall,dist_zero_right]
      have hh := norm_sub_le (D + row k v) (row k v)
      rw [add_sub_cancel_right] at hh
      linarith only [ht,hu,hh,row_bound k v]
    · rw [indicator_of_notMem hv]
      exact zero_le
  have hu : (volume.prod rows) E ≤ Y * rows T := by
    rw [Measure.prod_apply_symm he,← setLIntegral_const T,
      ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun D => ?_
    by_cases hd : D ∈ T
    · rw [indicator_of_mem hd]
      refine le_trans ?_ (h D)
      exact measure_mono fun _ hh => hh.2
    · rw [indicator_of_notMem hd]
      have hz : (fun v => (v,D)) ⁻¹' E = ∅ :=
        eq_empty_of_forall_notMem fun _ h => hd h.1.2
      rw [hz,measure_empty]
  have hv : volume B ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  apply (ENNReal.mul_le_mul_iff_left hv measure_ball_lt_top.ne).mp
  refine (hl.trans hu).trans_eq ?_
  rw [rowCost,ENNReal.ofReal_div_of_pos unitVolume_pos,ofReal_measureReal measure_closedBall_lt_top.ne,
    Angle.unitVolume,ofReal_measureReal measure_ball_lt_top.ne,mul_comm _ Y,mul_assoc,
    ENNReal.div_mul_cancel hv measure_ball_lt_top.ne]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
