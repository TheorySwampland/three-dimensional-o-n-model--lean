module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Radius

/-! The inverse cube of the capped radius is integrable even when the registration region has several distant components. Only the volume of the region and the old diagram enter the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

theorem mass_bound (w : Flow.Family) (hb : 0 < b) :
    (b^3)⁻¹ * mass (centers w) (radii w) b ≤ w.1 * unitVolume := by
  let z := centers w
  have h : balls z (radii w) b ⊆ ⋃ i, ball (center (z i)) b := by
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hf : volume (⋃ i, ball (center (z i)) b) ≠ ⊤ := by
    refine ((measure_iUnion_le _).trans_lt ?_).ne
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono h hf).trans
    (measureReal_iUnion_fintype_le _)) (by positivity : 0 ≤ (b^3)⁻¹)).trans ?_
  simp only [ball_volume _ hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem extra_bound (w : Flow.Family) (hb : 0 < b) (hb' : b ≤ 2) :
    (∫⁻ y in {y | reach (centers w) (radii w) y < b},
      ENNReal.ofReal ((reach (centers w) (radii w) y)^3)⁻¹) ≤
      ENNReal.ofReal (3 * gaps w.2 2 + w.1 * unitVolume) := by
  by_cases hz : w.1 = 0
  · have : IsEmpty (Fin w.1) := hz.symm ▸ (inferInstance : IsEmpty (Fin 0))
    simp only [reach,iInf,Set.range_eq_empty,Real.sInf_empty,zero_pow (by decide : 3 ≠ 0),
      inv_zero,ENNReal.ofReal_zero,lintegral_zero,zero_le]
  have : Nonempty (Fin w.1) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hz)
  refine (bulk_bound (radii_pos w) (measurableSet_lt measurable_reach measurable_const)
    (fun _ h => h)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (omega_mono (radii_pos w) hb') zero_le_three) (mass_bound w hb)

theorem cap_integral (hb : 0 < b) (hb' : b ≤ 2) (w : Flow.Family)
    (hE : volume E ≠ ⊤) :
    (∫⁻ y in E, ENNReal.ofReal ((cap b w y)^3)⁻¹) ≤
      ENNReal.ofReal ((b^3)⁻¹ * volume.real E + (3 * gaps w.2 2 + w.1 * unitVolume)) := by
  let U := {y | reach (centers w) (radii w) y < b}
  let f := fun y => ENNReal.ofReal ((reach (centers w) (radii w) y)^3)⁻¹
  have hu : MeasurableSet U := measurableSet_lt measurable_reach measurable_const
  have hp : 0 ≤ gaps w.2 2 := Volume.nonneg _ _ _
  have hv := unitVolume_pos
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) measureReal_nonneg) (by positivity),
    ENNReal.ofReal_mul (by positivity),ofReal_measureReal hE]
  refine le_trans (b := ∫⁻ y in E, ENNReal.ofReal (b^3)⁻¹ + U.indicator f y) ?_ ?_
  · refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy,cap]
      split
      · exact le_add_of_nonneg_right zero_le
      · rw [min_eq_right (le_of_lt hy)]
        exact le_add_of_nonneg_left zero_le
    · have hh : b ≤ reach (centers w) (radii w) y := not_lt.mp hy
      simp only [cap,min_eq_left hh,ite_self]
      exact le_add_of_nonneg_right zero_le
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ]
  refine add_le_add le_rfl ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
  rw [lintegral_indicator hu]
  exact extra_bound w hb hb'

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
