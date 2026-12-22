module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Slice

/-! Bound the joint volume after rotating the coefficient pairs.
One row may be selected separately in each section of the value
matrix. No choice of this row needs to be made measurably. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open MeasureTheory Wave Set Metric
open Angle (Direction area)
open scoped ENNReal

variable {θ : ℝ} {S : Set Direction} {A : Form}

theorem continuous_tilt {T : Type*} [TopologicalSpace T] {A : T → Form}
    {D : T → Table} (ha : Continuous A) (hd : Continuous D) (θ : ℝ) :
    Continuous fun x => tilt (A x) θ (D x) :=
  ha.clm_comp (continuous_const.add ((continuous_matrix.comp hd).const_smul θ))

theorem row_density (hA : 0 < ‖A‖) (hθ : 0 < θ) (ht : 12*θ ≤ 1/2)
    (hS : MeasurableSet S) {E : Set Table} (he : MeasurableSet E)
    (hd : ∀ D ∈ E, D ∈ closedBall (0:Table) 2 ∧ direction (tilt A θ D) ∈ S) :
    rows E ≤ ENNReal.ofReal rowCost * (ENNReal.ofReal (2700/θ^2) * area S) := by
  obtain ⟨k,hk⟩ := large_row hA
  have ha : θ/3 ≤ |θ * A (axis k) / ‖A‖| := by
    rw [abs_div,abs_mul,abs_of_pos hθ,abs_of_pos hA,le_div_iff₀ hA]
    linarith only [mul_le_mul_of_nonneg_left hk hθ.le]
  refine row_average k he (fun _ h => (hd _ h).1) fun D =>
    le_trans ?_ (affine_volume (imageVector A θ D) ha hθ ht hS)
  refine measure_mono fun v hv => ?_
  obtain ⟨hu,hs⟩ := hd (D + row k v) hv
  rw [mem_preimage,← image_shift]
  exact tilt_mem hA hθ ht hu hs

def cost : ℝ := rows.real (closedBall (0:Table) 2) * (rowCost * 2700)

theorem cost_pos : 0 < cost :=
  mul_pos (ENNReal.toReal_pos
    (measure_closedBall_pos rows 0 (by norm_num : (0:ℝ)<2)).ne' measure_closedBall_lt_top.ne)
    (mul_pos rowCost_pos (by norm_num))

theorem joint_density {G : Table → Form} (hc : Continuous G) (hp : ∀ V, 0 < ‖G V‖)
    (hθ : 0 < θ) (ht : 12*θ ≤ 1/2) (hS : MeasurableSet S) :
    raw ((closedBall (0:Table) 2 ×ˢ closedBall (0:Table) 2) ∩
      (fun z : Pair => direction (tilt (G z.1) θ z.2)) ⁻¹' S) ≤
        ENNReal.ofReal (cost/θ^2) * area S := by
  let T := closedBall (0:Table) 2
  let E := (T ×ˢ T) ∩ (fun z : Pair => direction (tilt (G z.1) θ z.2)) ⁻¹' S
  let C := ENNReal.ofReal rowCost * (ENNReal.ofReal (2700/θ^2) * area S)
  have he : MeasurableSet E := (measurableSet_closedBall.prod measurableSet_closedBall).inter
    (hS.preimage (measurable_direction (continuous_tilt (hc.comp continuous_fst) continuous_snd θ)))
  have hu : raw E ≤ C * rows T := by
    rw [raw,Measure.prod_apply he,← setLIntegral_const T,
      ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun V => ?_
    by_cases hv : V ∈ T
    · rw [indicator_of_mem hv]
      exact row_density (hp V) hθ ht hS (he.preimage (measurable_const.prodMk measurable_id))
        fun D hD => ⟨hD.1.2,hD.2⟩
    · rw [indicator_of_notMem hv]
      have hz : Prod.mk V ⁻¹' E = ∅ := eq_empty_of_forall_notMem fun _ h => hv h.1.1
      rw [hz,measure_empty]
  refine hu.trans_eq ?_
  have h₁ := rowCost_pos
  have h₂ : 0 ≤ rows.real T := measureReal_nonneg
  rw [cost,show closedBall (0:Table) 2 = T from rfl,mul_div_assoc,mul_div_assoc,
    ENNReal.ofReal_mul h₂,ENNReal.ofReal_mul h₁.le,ofReal_measureReal measure_closedBall_lt_top.ne]
  unfold C
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
