module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Transfer

/-! Uniform preparation at the measured lattice radius. First
choose a small fixed fraction. Then choose the full-state error
using the finite cost of changing units at this fraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Filter MeasureTheory Critical
open NonGaussian (betaChi)
open Prediction (Probe Approx normalized normalized_bounded normalized_local)
open Stress.Fixed (prediction IsBoundedObservable gibbsAverage)
open Stress.Fixed.Construction
open Stress.Fixed.Shell (mirror Transfers)
open Stress.Fixed.Construction.Trim (clip bounded_clip clip_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t r n : ℕ}
  {X Y Z : Probe} {C D ε η : ℝ}

open Bond (Recovers ball)
open Stress.Fixed.Shell (transfers)
open Stress.Fixed.Construction (gibbsAverage_tower)

variable {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}

theorem own (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (htw : Current.BoundedTwist) (he : 0 < ε) :
    ∃ D ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop, Approx (normalized ν n) n ε D := by
  have hs := h.onClusters hν hf
  obtain ⟨A,hA,ha⟩ := cubic hν hS hf hs (fun _ h => h.2)
  obtain ⟨H,hH,hm⟩ := mean_bound hν htw hA ha
  obtain ⟨C,hC,htr⟩ := transfers hν htw (show 0 ≤ (4:ℝ) by norm_num)
  let a := min (1/2) (ε / 2 / (C * H * A))
  have hp : 0 < a := by unfold a; positivity
  have ha' : C * H * A * a ≤ ε / 2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  obtain ⟨B,hB,hb⟩ := Prediction.ratio_bound hν hS hf hs (fun _ h => h.2) hp
  let η := ε / 2 / (B * C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,hD,hd⟩ := recover h hν hf hη
  have ht := tendsto_nat_floor_mul_atTop _ hp
  refine ⟨B * D,by positivity,?_⟩
  filter_upwards [hb, ht.eventually hd, ht.eventually hm, ht.eventually htr,
    ht.eventually_gt_atTop 0] with n hbn hdn hmn htn hpos
  let t := ⌊a * (n:ℝ)⌋₊
  have hu : (t : ℝ) ≤ a * n := Nat.floor_le (by positivity)
  have htn' : 2*t ≤ n := by
    have hh : (t : ℝ) ≤ 1/2 * (n:ℝ) :=
      hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
    exact_mod_cast (by linarith : (2:ℝ)*t ≤ n)
  have hle : t ≤ n := by omega
  obtain ⟨Z,hZ,hZ',hz⟩ := hdn
  have hw := transfer hν hC hpos htn' hη.le hD
    (normalized_bounded ν t) (normalized_local ν t hpos)
    ((normalized_bounded ν t).gibbsAverage (ball t)) hZ hZ'
    (gibbsAverage_tower (ball_inside hpos) (normalized_bounded ν t)) hz (by
      simpa only [Real.rpow_ofNat] using htn n htn')
  refine rescale hν hw hD hbn ?_
  have hs' : (t:ℝ) / n ≤ a :=
    (div_le_iff₀ (Nat.cast_pos.mpr (hpos.trans_le hle))).mpr hu
  refine (transfer_cost hν hpos hle hC hH hA hη.le hmn hs' (ha t n hpos hle) hbn).trans ?_
  rw [show B * C * η = ε/2 from mul_div_cancel₀ _ (mul_pos hB hC).ne']
  exact (add_le_add ha' le_rfl).trans_eq (add_halves _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
