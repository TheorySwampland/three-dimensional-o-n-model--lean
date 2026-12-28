module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Embedding
import Mathlib.Tactic.Linarith

/-! Uniform magnetic history puts the smoothed density and the
smoothed charge within bounded distance of their actual logarithms
at every radius. The same is then true of the running maximum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record

open NonGaussian StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History
open Scaling.Thermal.Length (X)
open Region.Sparse (critical)

variable {α H ρ : ℝ}

theorem regular (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j))
    (hρ : 3-α < ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ,
      Charge.Regular (Qualification.amplitude (XY.freeState betaChi)) (-ρ) C (2^j) := by
  obtain ⟨C,hC,h⟩ := Scaling.Thermal.Length.Marked.Transfer.uniform
    hα (by linarith only [hα']) hρ hr (zero_lt_one.trans_le hH)
  exact ⟨C, hC, fun j => h critical j (hu j)⟩

private theorem density_upper {ν : State} (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H)
    (hu : ∀ j : ℕ, Charge.Regular (boxSum ν) (1+α) H (2^j))
    (hρ : 3-α < ρ) (j : ℕ) :
    smooth (density ν) ρ j ≤ Real.logb 2 H + density ν j := by
  refine smooth_le_iff.mpr fun i hi => ?_
  have hl := Long.Range.regular_log (ρ := -(1+α)) (Threshold.boxSum_pos hν)
    hH (v := j) (by rw [neg_neg]; exact hu j) hi
  have ht := mul_le_mul_of_nonneg_right (show 2-α ≤ ρ by linarith only [hρ])
    (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hi))
  unfold density IntegerCharge.Growth.History.mass
  linarith only [hl, ht]

private theorem charge_upper {ν : State} {K : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K)
    (hu : ∀ j : ℕ, Charge.Regular (Qualification.amplitude ν) (-ρ) K (2^j)) (j : ℕ) :
    smooth (charge ν) ρ j ≤ Real.logb 2 K + charge ν j := by
  refine smooth_le_iff.mpr fun i hi => ?_
  have hl := Long.Range.regular_log (Qualification.amplitude_pos hν) hK (hu j) hi
  unfold charge
  linarith only [hl]

theorem compare (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j))
    (hρ : 3-α < ρ) (hr : ρ < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      |saved (XY.freeState betaChi) ρ j -
        (density (XY.freeState betaChi) j - charge (XY.freeState betaChi) j)| ≤ C := by
  let ν := XY.freeState betaChi
  have hν : IsFreeBoundaryState betaChi ν := Threshold.free_at_chi
  obtain ⟨K, hK, hk⟩ := regular hα hα' hH hu hρ hr
  obtain ⟨D, _, hd⟩ := saved_le hν (by linarith only [hρ,hα']) hr
  let C := max 0 (max (Real.logb 2 K) (D + Real.logb 2 H))
  have h₁ : Real.logb 2 K ≤ C := (le_max_left ..).trans (le_max_right ..)
  have h₂ : D + Real.logb 2 H ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, le_max_left .., fun j => ?_⟩
  have hv : loss ν ρ j ≤ saved ν ρ j := le_peak _ le_rfl
  have hw := hd j
  have hx := density_upper (α := α) hν (zero_lt_one.trans_le hH) hu hρ j
  have hb := charge_upper hν (zero_lt_one.trans_le hK) hk j
  unfold loss at hv hw
  change |saved ν ρ j - (density ν j - charge ν j)| ≤ C
  exact abs_le.mpr ⟨by linarith only [hv, le_smooth (density ν) ρ j, hb, h₁],
    by linarith only [hw, hx, le_smooth (charge ν) ρ j, h₂]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
