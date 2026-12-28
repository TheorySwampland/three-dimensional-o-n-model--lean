module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Root

/-! The one-sided bound on charge volume weight controls a fixed
change of radius, including the quarter scale from the local window.
Only finitely many centers are relevant before sending the free
volume to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (axial axial_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record
open Scaling.Record.Axis (volumeWeight)

local notation "ν" => XY.freeState betaChi

variable {j l d : ℕ}

theorem records
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j) :
    ∃ C ≥ (1:ℝ), ∀ j : ℕ, Charge.Regular (amplitude ν) (-(3/2)) C (2^j) := by
  obtain ⟨C,hC,h⟩ := hw
  refine ⟨max 1 ((2:ℝ)^(3/2:ℝ) * Real.sqrt C),le_max_left ..,fun j r hr hs => ?_⟩
  refine (Axis.amplitude_record free_at_chi hC (fun i hi => h i j hi) r hr hs).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (Real.rpow_nonneg (by positivity) _)) (amplitude_pos free_at_chi _).le

theorem quarter (h : d + 2 ≤ j) : (2:ℕ)^(j-d) / 4 = 2^(j-(d+2)) := by
  rw [show j-d = j-(d+2)+2 by omega,pow_add]
  exact Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ)^2)

theorem previous
    (hw : ∃ C > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ C * volumeWeight ν j)
    (d : ℕ) :
    ∃ C > (0:ℝ), ∀ j ≥ d+2,
      amplitude ν (2^(j-d)/4) ≤ C * amplitude ν (2^j) := by
  obtain ⟨A,hA,h⟩ := records hw
  obtain ⟨C,hC,hc⟩ := Contact.amplitude_near free_at_chi (zero_lt_one.trans_le hA) (3/2) (d+2)
  refine ⟨C,hC,fun j hj => ?_⟩
  rw [quarter hj]
  exact hc _ _ (by omega) (h _)

theorem contract {K : ℕ} (h : K ≤ 2^d) (hj : l+d ≤ j) :
    K * 2^(j-(l+d)) ≤ (2:ℕ)^(j-l) := by
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add,show d+(j-(l+d)) = j-l by omega]

theorem fourth (h : l+2 ≤ d) (hj : d ≤ j) :
    (2:ℝ)^(j-d) ≤ 2^(j-l) / 4 := by
  rw [le_div_iff₀' (by norm_num),show 4 = (2:ℝ)^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem room (V : Contact.Annulus) (j a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Contact.region V j, ∀ z : Site,
      dist z x ≤ (2:ℝ)^j → Contact.around z a ⊆ box N := by
  refine (eventually_all_finset _).mpr fun x _ => ?_
  have he : ∀ᶠ N : ℕ in atTop, ∀ z ∈ Contact.around x (2^j), Contact.around z a ⊆ box N :=
    (eventually_all_finset _).mpr fun z _ => eventually_subset_box _
  filter_upwards [he] with N hN z hz
  exact hN z (Contact.around_mem.mpr (by simpa only [← dist_eq_norm,Nat.cast_pow,Nat.cast_two] using hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
