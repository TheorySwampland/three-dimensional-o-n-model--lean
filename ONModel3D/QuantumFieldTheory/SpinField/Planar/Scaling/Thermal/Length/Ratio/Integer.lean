module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Transfer

/-! The ratio estimate at arbitrary integer radii in the same mass
window. Round the inner radius up and the outer radius down. Each
rounding step only uses the ordinary density comparison and monotonicity
of the second harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Critical.Drop (axial)

variable {β D c M δ : ℝ} {r R : ℕ}

namespace Ratio

/-- Ratio at a lattice distance, in the normalization of reheat/prefix. -/
def value (β : ℝ) (r : ℕ) :=
  amplitude (XY.freeState β) r / axial (XY.freeState β) r

theorem value_pos (hb : 0 < β) (r : ℕ) : 0 < value β r :=
  div_pos (amplitude_pos hb _) (free_axial_pos hb _)

theorem nearby (hc : 0 < c) (hd : Density D c)
    (hb : β ∈ Set.Icc (betaChi/2) betaChi) (hr : 1 ≤ r) (hrR : r ≤ R)
    (hR : R ≤ 2*r) (hw : (R:ℝ) * m β ≤ D) :
    value β R ≤ (pointDecayConstant * 2^3 / c) * value β r := by
  have hβ := in_band hb
  have hν := Return.Active.of_mem hβ
  have hP := pointDecayConstant_pos
  have hu : axial (XY.freeState β) r ≤
      pointDecayConstant * 2^3 * NonGaussian.Threshold.boxDensity (XY.freeState β) R := by
    have ht := Window.point_density hν (show 0 < R from hr.trans hrR) (by decide : 0 < 2)
      (z := Pi.single 0 (r:ℤ)) (by
        rw [Pi.norm_single,Int.norm_eq_abs,Nat.cast_ofNat]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hR)
    rw [Nat.cast_ofNat] at ht
    exact ht
  have hl := hd β hb R (hr.trans hrR) hw
  have hg : axial (XY.freeState β) r ≤
      (pointDecayConstant * 2^3 / c) * axial (XY.freeState β) R :=
    hu.trans ((le_of_eq (by field_simp : _ = (pointDecayConstant * 2^3 / c) *
      (c * NonGaussian.Threshold.boxDensity (XY.freeState β) R))).trans
        (mul_le_mul_of_nonneg_left hl (by positivity)))
  rw [value,value,← mul_div_assoc,div_le_div_iff₀ (free_axial_pos hβ.1 _)
    (free_axial_pos hβ.1 _)]
  exact (mul_le_mul (amplitude_antitone hβ.1.le hrR) hg (free_axial_pos hβ.1 _).le
    (amplitude_pos hβ.1 _).le).trans_eq (by ring)

theorem transfer (hc : 0 < c) (hd : Density D c) (hδ : 0 ≤ δ)
    (h : ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ i j : ℕ, i ≤ j → (2:ℝ)^j * m β ≤ D →
      δ * ((j:ℝ)-i) - M ≤ logRatio β i - logRatio β j) :
    ∃ Q > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r R : ℕ,
      1 ≤ r → r ≤ R → (R:ℝ) * m β ≤ D →
      value β R ≤ Q * ((r:ℝ)/R)^δ * value β r := by
  let L := pointDecayConstant * 2^3 / c
  have hP := pointDecayConstant_pos
  have hL : 0 < L := by unfold L; positivity
  let A := max (M + 2*δ + 2*Real.logb 2 L) (δ + Real.logb 2 L)
  refine ⟨(2:ℝ)^A,by positivity,fun β hb r R hr hrR hw => ?_⟩
  have hβ := in_band hb
  have hv := value_pos hβ.1
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  apply (Real.logb_le_logb one_lt_two (hv R) (mul_pos (by positivity) (hv r))).mp
  rw [Real.logb_mul (by positivity) (hv _).ne',Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow two_pos (by norm_num),Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div hr'.ne' hR'.ne']
  have local_bound {l n : ℕ} (hl : 1 ≤ l) (hl₁ : l ≤ n) (hl₂ : n ≤ 2*l) (hn : n ≤ R) :
      Real.logb 2 (value β n) ≤ Real.logb 2 L + Real.logb 2 (value β l) := by
    rw [← Real.logb_mul hL.ne' (hv _).ne']
    exact Real.logb_le_logb_of_le one_lt_two (hv _)
      (nearby hc hd hb hl hl₁ hl₂ (window_mono hβ hn hw))
  have h₁ := (round_bound hβ hr).1
  have h₂ := (round_bound hβ (hr.trans hrR)).2.1
  have h₃ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  have h₄ : 2^Nat.log 2 r ≤ r := Nat.pow_log_le_self _ (by omega)
  have h₅ : 2^Nat.log 2 R ≤ R := Nat.pow_log_le_self _ (by omega)
  rcases le_or_gt (Nat.log 2 r + 1) (Nat.log 2 R) with hj|hj
  · have hm := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj).trans h₅
    have h₆ := local_bound hr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
      (by rw [pow_succ']; exact Nat.mul_le_mul_left _ h₄) hm
    have h₇ := local_bound (one_le_pow₀ one_le_two) h₅ (by rw [← pow_succ']; exact h₃.le) le_rfl
    have h₈ := h β hb _ _ hj (dyadic_window hβ (hr.trans hrR) hw)
    rw [Nat.cast_succ] at h₈
    change _ ≤ Real.logb 2 (value β (2^(Nat.log 2 r + 1))) -
      Real.logb 2 (value β (2^Nat.log 2 R)) at h₈
    have hA : M + 2*δ + 2*Real.logb 2 L ≤ A := le_max_left _ _
    linarith only [hA,h₆,h₇,h₈,mul_le_mul_of_nonneg_left h₁ hδ,mul_le_mul_of_nonneg_left h₂ hδ]
  · have h₆ : Nat.log 2 R ≤ Nat.log 2 r := by omega
    have h₇ : R ≤ 2*r := by
      rw [pow_succ'] at h₃
      exact h₃.le.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) h₆).trans h₄))
    have h₈ : Real.logb 2 R ≤ Real.logb 2 r + 1 :=
      h₂.trans (add_le_add_left ((Nat.cast_le.mpr h₆).trans h₁) _)
    have hA : δ + Real.logb 2 L ≤ A := le_max_right _ _
    linarith only [hA,local_bound hr hrR h₇ le_rfl,mul_le_mul_of_nonneg_left h₈ hδ]

end Ratio

theorem Meeting.ratio_integer (h : Meeting D) (hc : 0 < c) (hd : Density D c) :
    ∃ Q > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      (R:ℝ) * m β ≤ D → Ratio.value β R ≤ Q * Ratio.value β r := by
  obtain ⟨M,_,hm⟩ := h.comparison hc hd
  have he := Ratio.transfer hc hd (M := M) (δ := 0) le_rfl (by
    intro β hb i j hij hw
    linarith only [hm β hb i j hij hw])
  simpa only [Real.rpow_zero,mul_one] using he

/-- Uniform decay of the ratio at arbitrary lattice radii once the
return obstruction has been established. -/
theorem Meeting.ratio_decay (h : Meeting D) (hc : 0 < c) (hd : Density D c) (hp : NoPlateau) :
    ∃ δ > (0:ℝ), ∃ Q > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r R : ℕ,
      1 ≤ r → r ≤ R → (R:ℝ) * m β ≤ D →
      Ratio.value β R ≤ Q * ((r:ℝ)/R)^δ * Ratio.value β r := by
  obtain ⟨M,hM,hm⟩ := h.comparison hc hd
  obtain ⟨δ,hδ,he⟩ := hm.decay hM hp
  exact ⟨δ,hδ,Ratio.transfer hc hd hδ.le he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
end
