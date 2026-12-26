module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Log
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the density and charge envelopes at their respective
record times. Between records both logarithmic envelopes have the
same downward slope, so the comparison loses only a constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian Budget Threshold Qualification Long.Range

variable {ν : State} {ρ : ℝ}

private theorem record_ratio (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k t : ℕ, k ≤ t → IsRecord (density ν) (-ρ) k →
      IsRecord (charge ν) (-ρ) t →
      density ν k - smooth (charge ν) ρ k ≤ density ν t - charge ν t + C := by
  obtain ⟨c,hc,hl⟩ := lower_at_record hν (sub_pos.mpr hr) 1
  obtain ⟨A,hA,htri⟩ := triangle hν hρ hr
  refine ⟨max 0 (Real.logb 2 A - Real.logb 2 c),le_max_left ..,fun k t hkt hk ht => ?_⟩
  have hg := hl k (mass_record hk)
  rw [one_mul] at hg
  have hd (i : ℕ) := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^i)
  have hb := amplitude_pos hν (2^t)
  have hw := (amplitude_pos hν (2^k)).trans_le (self_le_dyadicWeight (amplitude ν) ρ k)
  have hh := Real.logb_le_logb_of_le one_lt_two (mul_pos hb (mul_pos hc (hd k)))
    ((mul_le_mul_of_nonneg_left hg hb.le).trans (htri k t hkt ht))
  have hx (i : ℕ) : Real.logb 2 (boxDensity ν (2^i)) = density ν i := log_density hν i
  rw [Real.logb_mul hb.ne' (mul_pos hc (hd k)).ne',Real.logb_mul hc.ne' (hd k).ne',
    Real.logb_mul (mul_pos hA (hd t)).ne' hw.ne',Real.logb_mul hA.ne' (hd t).ne',
    hx k,hx t,← smooth_charge hν,show Real.logb 2 (amplitude ν (2^t)) = charge ν t from rfl] at hh
  refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
  linarith only [hh]

theorem ratio (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ, i ≤ j → loss ν ρ i ≤ loss ν ρ j + C := by
  obtain ⟨C,hC,h⟩ := record_ratio hν hρ hr
  refine ⟨C,hC,fun i j hij => ?_⟩
  obtain ⟨t,htj,ht,he⟩ := smooth_at (charge ν) ρ j
  unfold loss
  rcases le_total t i with hti | hit
  · linarith only [he,hC,smooth_slide (density ν) ρ hij,
      smooth_slide (charge ν) ρ hti,le_smooth (charge ν) ρ t]
  obtain ⟨k,hki,hk,hx⟩ := smooth_at (density ν) ρ i
  linarith only [he,hx,h k t (hki.trans hit) hk ht,
    smooth_slide (charge ν) ρ hki,smooth_slide (density ν) ρ htj,le_smooth (density ν) ρ t]

theorem saved_le (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, saved ν ρ j ≤ loss ν ρ j + C := by
  obtain ⟨C,hC,h⟩ := ratio hν hρ hr
  exact ⟨C,hC,fun j => peak_le_iff.mpr fun i hi => h i j hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
