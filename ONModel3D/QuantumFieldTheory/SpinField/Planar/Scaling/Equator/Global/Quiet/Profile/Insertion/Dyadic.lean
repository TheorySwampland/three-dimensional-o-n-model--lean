module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum radius increments charged at the larger radius. A final
shortening by any factor between one and two is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Real

def dyadicCost (p : ℝ) := (1 - (1/2:ℝ)^p)⁻¹

variable {p K r d : ℝ}

theorem dyadicCost_ge (hp : 0 < p) : 1 ≤ dyadicCost p := by
  have h : (1/2:ℝ)^p < 1 := rpow_lt_one (by norm_num) (by norm_num) hp
  exact one_le_inv₀ (sub_pos.mpr h) |>.mpr (sub_le_self _ (by positivity))

private theorem dyadic_add (hp : 0 < p) (hd : 0 < d) (K : ℝ) :
    K * dyadicCost p * (d/2)^p + K * d^p = K * dyadicCost p * d^p := by
  have h : (1/2:ℝ)^p < 1 := rpow_lt_one (by norm_num) (by norm_num) hp
  have he : dyadicCost p * (1/2:ℝ)^p + 1 = dyadicCost p := by
    have hv : dyadicCost p * (1 - (1/2:ℝ)^p) = 1 := inv_mul_cancel₀ (sub_pos.mpr h).ne'
    linarith only [hv]
  rw [show d/2 = 1/2*d by ring,mul_rpow (by norm_num) hd.le]
  calc
    _ = K * (dyadicCost p * (1/2:ℝ)^p + 1) * d^p := by ring
    _ = _ := by rw [he]

theorem dyadic (hr : 0 < r) (hd : r ≤ d) (hp : 0 < p) (hK : 0 ≤ K) (G : ℝ → ℝ)
    (h : ∀ u v : ℝ, r ≤ u → u ≤ v → v ≤ d → v ≤ 2*u → |G u - G v| ≤ K * v^p) :
    |G r - G d| ≤ K * dyadicCost p * d^p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/r) one_lt_two
  rw [div_lt_iff₀ hr] at hn
  have hc := dyadicCost_ge hp
  induction n generalizing d with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact (hn.not_ge hd).elim
  | succ n ih =>
    have h₀ := hr.trans_le hd
    rcases le_or_gt d (2*r) with hu | hu
    · exact (h r d le_rfl hd le_rfl hu).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hK hc) (rpow_nonneg h₀.le _))
    have hu' : d/2 ≤ d := by linarith only [h₀]
    have hs : r ≤ d/2 := by linarith only [hu]
    have hn' : d/2 < 2^n * r := by
      rw [pow_succ] at hn
      linarith only [hn]
    have hi := ih hs (fun x y hx hy hv => h x y hx hy (hv.trans hu')) hn'
    have he := h (d/2) d hs hu' le_rfl (by linarith)
    exact (abs_sub_le _ (G (d/2)) _).trans ((add_le_add hi he).trans_eq (dyadic_add hp h₀ K))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
