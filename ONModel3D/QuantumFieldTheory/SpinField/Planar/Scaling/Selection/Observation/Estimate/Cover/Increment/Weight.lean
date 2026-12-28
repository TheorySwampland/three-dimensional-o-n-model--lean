module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Order

/-! Keep two spare powers of the mirror height. The square of the
remaining magnetic weight is the radius times the box susceptibility,
so the same weight pays every smaller mirror. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Construction.Displacement
open Thermal.Dose.Transport (magnet magnet_pos)
open Common (spin spin_local)
open Shell (mirror)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Thermal.Exclusion.Wall.Response.Vector
open Threshold (betaChi_pos)

theorem weight_mono (hν : IsFreeBoundaryState betaChi ν)
    {r s : ℕ} (hr : 0 < r) (hs : r ≤ s) :
    (r:ℝ)^2 * magnet ν r ≤ (s:ℝ)^2 * magnet ν s := by
  have hb : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos, le_rfl⟩
  have he (l : ℕ) (hl : 0 < l) :
      ((l:ℝ)^2 * magnet ν l)^2 = l * Thermal.Length.X betaChi l := by
    have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
    rw [mul_pow, ← level_eq hν, Thermal.Length.Weak.level_sq hb]
    field_simp
  have hm := magnet_pos hν (hr.trans_le hs)
  apply le_of_sq_le_sq _ (by positivity)
  rw [he _ hr, he _ (hr.trans_le hs)]
  exact mul_le_mul (Nat.cast_le.mpr hs) (Thermal.Length.mono hb hs)
    (Thermal.Length.positive hb _).le (Nat.cast_nonneg _)

theorem spin_mirror (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ A > (0:ℝ), ∀ h : ℕ, 64 ≤ h → ∀ d : Fin 2,
      mirror ν (spin d) (h/2) ≤ A * magnet ν h := by
  obtain ⟨C,hC,hc⟩ := Thermal.Exclusion.Wall.Prediction.pin ht
  obtain ⟨B,hB,hb⟩ := spin_prediction_upper hν hC hc
  refine ⟨C * B * 512, by positivity, ?_⟩
  intro h hh d
  have hr : 0 < h/32 := by omega
  have hu := Shell.mirror_le_prediction_bounded hν hr hC (hc _ hr)
    (coordinate_bounded 0 d) (spin_local d _) (by omega : 8*(h/32) < h/2)
  have hm := Face.magnet_le hν hr (by omega : h/32 ≤ h) (by omega)
  refine hu.trans ((mul_le_mul_of_nonneg_left ((hb _ hr d).trans
    (mul_le_mul_of_nonneg_left hm hB.le)) hC.le).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
