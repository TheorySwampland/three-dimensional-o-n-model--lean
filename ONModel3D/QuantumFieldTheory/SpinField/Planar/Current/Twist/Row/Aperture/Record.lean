module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Transfer

/-! Strict growth above three halves on the critical lattice. All
base-two intervals are treated at once, followed by one rounding
step from dyadic to arbitrary integer radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Budget (dyadicLog dyadicLog_mono)
open NonGaussian.Threshold (free_at_chi boxSum_pos boxSum_mono)
open IntegerCharge.Growth.History (peak_mono)
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Newton.Contact (Roots)

variable {l : ℕ} {α H K : ℝ}

theorem dyadic (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 0 K l)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j)) (hq : Quiet) :
    ∃ η C : ℝ, 0 < η ∧ ∀ i j : ℕ, i ≤ j →
      (3/2+η) * ((j:ℝ)-i) ≤ dyadicLog (X betaChi) j - dyadicLog (X betaChi) i + C := by
  let ρ := 3 - α/2
  have hρ : 3-α < ρ := by unfold ρ; linarith only [hα]
  have hr' : ρ < 3 := by unfold ρ; linarith only [hα]
  obtain ⟨ε,ζ,A,hε,hζ,hg⟩ := hq
  obtain ⟨B,hb⟩ := Meeting.growth hl hK hr hα hα' hH hu hρ hr' ε hε
  have hp := pays hα hα' hH hu hρ hr' hε
  have hm : Monotone (dyadicLog (X betaChi)) :=
    dyadicLog_mono (boxSum_pos free_at_chi) (boxSum_mono free_at_chi)
  exact gain hm (peak_mono _) hp hζ hg hb

theorem growth (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 0 K l)
    (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j)) (hq : Quiet) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧ ∀ s : ℕ, Charge.Regular (X betaChi) (3/2+η) C s := by
  obtain ⟨η,D,hη,h⟩ := dyadic hl hK hr hα hα' hH hu hq
  obtain ⟨C, _, hc⟩ := Scaling.Record.Axis.lower_of_dyadic (D := D) free_at_chi
    (show (0:ℝ) ≤ 3/2 + η by positivity)
    (fun i j hij => sub_le_iff_le_add.mpr (h i j hij))
  refine ⟨η, max 1 C, hη, le_max_left .., fun s r hr' hrs => ?_⟩
  exact (hc s r hr' hrs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    (boxSum_pos free_at_chi s).le)

theorem of_superlinear (hl : 4 ≤ l) (hK : 0 ≤ K) (hr : Roots 0 K l)
    (hα : 0 < α) (hH : 0 < H)
    (hu : ∀ s : ℕ, 1 ≤ s → Charge.Regular (X betaChi) (1+α) H s) (hq : Quiet) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧ ∀ s : ℕ, Charge.Regular (X betaChi) (3/2+η) C s := by
  let a := min α (1/16)
  have ha : 0 < a := lt_min hα (by norm_num)
  have ha' : a < 1/8 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  refine growth hl hK hr ha ha' (le_max_left 1 H) ?_ hq
  intro j r hr' hrj
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'
  have ht := Real.rpow_le_rpow_of_exponent_ge
    (by positivity : 0 < (r:ℝ) / (↑(2^j:ℕ):ℝ))
    ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hrj))
    (show 1+a ≤ 1+α from add_le_add le_rfl (min_le_left ..))
  exact (hu _ (hr'.trans hrj) _ hr' hrj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_right ..) ht (by positivity) (hH.le.trans (le_max_right ..)))
    (boxSum_pos free_at_chi _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
