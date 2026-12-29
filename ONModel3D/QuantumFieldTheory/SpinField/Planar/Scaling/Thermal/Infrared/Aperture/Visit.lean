module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Amplify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagate the split estimate inward with one fixed constant.
No common choice of a finite volume is required at different temperatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture

open Filter
open scoped Topology InnerProductSpace

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Length
open NonGaussian.Qualification (amplitude)

variable {β D K A η C c : ℝ} {i j N : ℕ} {z : Site} {e : Site × Site}

def Nearby (D : ℝ) (l : ℕ) (A : ℝ) : Prop :=
  ∀ (β : ℝ), β ∈ Set.Icc (betaChi/2) betaChi → ∀ (i j : ℕ),
    i ≤ j → j ≤ i+l → (2:ℝ)^j * m β ≤ D → leg β i ≤ A * leg β j

theorem nearby (h : Length.Return.Powers D η C) (hη : 0 < η) (hC : 0 < C)
    (hd : Density D c) (hc : 0 < c) (l : ℕ) : ∃ A > (0:ℝ), Nearby D l A := by
  have hp := Critical.pointDecayConstant_pos
  refine ⟨C*(Critical.pointDecayConstant*C/c) * ((2:ℝ)^l)^3,by positivity,?_⟩
  intro β hb i j hij hl hw
  have hβ := in_band hb
  have hu := (h.second hC hd hc hb (one_le_pow₀ one_le_two)
    (Nat.pow_le_pow_right (by decide) hij) (by simpa using hw)).2
  rw [← div_le_iff₀ (leg_pos hβ.1 j)]
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hu
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ : 1 ≤ (2:ℝ)^j/2^i :=
    (one_le_div (by positivity)).mpr (pow_le_pow_right₀ one_le_two hij)
  have h₂ : (2:ℝ)^j/2^i ≤ (2:ℝ)^l := by
    rw [div_le_iff₀ (by positivity),← pow_add,add_comm]
    exact pow_le_pow_right₀ one_le_two hl
  refine (Real.rpow_le_rpow_of_exponent_le h₁
    (show 5/2-3*η ≤ (3:ℕ) by norm_num; linarith only [hη])).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ _

variable (h : Meeting D) (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hA : 0 ≤ A) (ha : Nearby D (h.L+4) A)
    (hK : h.K*A ≤ K) (hK' : h.K^2*A ≤ K)
include h hb hA ha hK hK'

theorem visit {i : ℕ} (hij : i+h.L ≤ j) (hw : (2:ℝ)^j * m β ≤ D) :
    ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends h.a h.A j z,
      hit (in_band hb).1.le N (h.B*2^i) z e * leg β i ≤ K*(g β j * leg β j) := by
  have hi := (in_band hb).1
  have hp := h.pos
  have hv : 0 < g β j := free_axial_pos hi _
  have hq := leg_pos hi j
  have hK₀ := (mul_nonneg hp.le hA).trans hK
  by_cases ht : i+4+h.L ≤ j
  · have hu := visit ht hw
    have hn := ha β hb i (i+4) (by omega) (by omega)
      (dyadic_mono (in_band hb) (by omega) hw)
    filter_upwards [h.relay _ hb i j hij hw,hu] with N hr hu z e he
    have hk := lifted (free_axial_pos hi _) (relative_pos hi i) hp.le (hit_nonneg _)
      (hr z e he) (h.split _ hb i j hij hw z e he)
    rw [← leg_eq hi,← leg_eq hi] at hk
    refine absorb (hit_nonneg _) hA (mul_pos hv hq).le hK₀ hk hn ?_ hK'
    refine (mul_le_mul_of_nonneg_right (wider _ ?_) (leg_pos hi _).le).trans (hu z e he)
    rw [pow_add,mul_comm (2^i),← mul_assoc,← mul_assoc]
    have hi' : 11*h.B ≤ h.B*2^4 := by omega
    exact Nat.mul_le_mul_right _ hi'
  have hn := ha β hb i j (by omega) (by omega) hw
  have hv' : g β j ≤ g β i :=
    (free_regular (in_band hb)).axial_antitone (Nat.pow_le_pow_right (by decide) (by omega))
  filter_upwards [h.outer _ hb i j hij hw] with N ho z e he
  have hh := (mul_le_mul (wider _ (Nat.le_mul_of_pos_left _ (by decide : (0:ℕ)<11))) hv'
    hv.le (hit_nonneg _)).trans (ho z e he)
  have hl := le_of_mul_le_mul_right (hh.trans_eq (show h.K*g β j^2 = h.K*g β j*g β j
    by ring)) hv
  exact (mul_le_mul hl hn (leg_pos hi i).le (mul_pos hp hv).le).trans
    ((mul_mul_mul_comm ..).trans_le (mul_le_mul_of_nonneg_right hK (mul_pos hv hq).le))
termination_by j-i
decreasing_by omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture
end
