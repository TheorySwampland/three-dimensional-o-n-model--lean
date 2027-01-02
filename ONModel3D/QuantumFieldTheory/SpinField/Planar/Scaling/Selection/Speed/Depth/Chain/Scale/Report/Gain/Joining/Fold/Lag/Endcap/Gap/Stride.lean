module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Spacing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fit k plus one equal logarithmic gaps into the available distance. The integer rounding affects the gain by at most a fixed factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Filter Real
open scoped Topology

def exponent (k : ℕ) : ℝ := (((2*(k+1):ℕ):ℝ))⁻¹

theorem exponent_pos (k : ℕ) : 0 < exponent k := by unfold exponent; positivity

variable {R h : ℝ} {d k : ℕ}

theorem fit (hR : 1 ≤ R) (hd : (d:ℝ) ≤ R) (hh : (200:ℝ)^(2*(k+1))*R ≤ h) :
    ∃ t : ℕ, 1 ≤ t ∧ (t:ℝ) ≤ h ∧ 16*(level d t (k+1):ℝ) ≤ h ∧
      (t:ℝ)⁻¹ ≤ 200*(R/h)^exponent k := by
  have hp := zero_lt_one.trans_le hR
  have hn : 0 < 2*(k+1) := by omega
  have hu : 200^(2*(k+1):ℕ) ≤ h/R := (le_div_iff₀ hp).mpr hh
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  let s := (h/R)^exponent k
  have hs : 200 ≤ s := by
    have hx := Real.rpow_le_rpow (by positivity) hu (exponent_pos k).le
    rwa [exponent,Real.pow_rpow_inv_natCast (by norm_num) hn.ne'] at hx
  have hs' : s^(2*(k+1)) = h/R :=
    Real.rpow_inv_natCast_pow (by positivity) hn.ne'
  have hs₁ : 1 ≤ s := by linarith only [hs]
  let t := ⌊s/100⌋₊
  have ht₁ : (t:ℝ) ≤ s/100 := Nat.floor_le (by positivity)
  have ht₂ : s/100 < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have ht : 1 ≤ t :=
    Nat.one_le_cast (α := ℝ) |>.mp (by linarith only [ht₂,hs])
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  refine ⟨t,ht,?_,?_,?_⟩
  · refine (ht₁.trans (div_le_self (by positivity) (by norm_num))).trans ?_
    exact (le_self_pow₀ hs₁ hn.ne').trans (hs'.trans_le (div_le_self hh'.le hR))
  · have hv : 16*(stride t:ℝ) ≤ s^2 := by
      rw [stride,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      linarith only [pow_le_pow_left₀ (by positivity) ht₁ 2,sq_nonneg s]
    have hb : 16*(stride t:ℝ)^(k+1) ≤ h/R := by
      rw [← hs',pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hv (k+1))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _))
        (by positivity)
    rw [level_eq,Nat.cast_mul,Nat.cast_pow,← mul_assoc]
    exact (mul_le_mul hb hd (Nat.cast_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ hp.ne')
  rw [show R/h = (h/R)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity)]
  change (t:ℝ)⁻¹ ≤ 200*s⁻¹
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ ht' (zero_lt_one.trans_le hs₁)]
  linarith only [ht₂,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
