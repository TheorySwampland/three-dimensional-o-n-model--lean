module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Growth

/-! Choose the starting cutoff proportional to the rectangle height. The real error absorbs the loss from the number of initial points before applying the harmonic measure estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open Real (exp log)
variable {a d q c K ρ : ℝ}

def parameter (D b : ℝ) (j : ℕ) := D * (1+b) * 4^j

theorem le_parameter (hD : 0 ≤ D) (hb : 0 ≤ b) (j : ℕ) :
    D ≤ parameter D b j := by
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  exact le_mul_of_one_le_right hD (by linarith)

theorem choose_size (q ρ d c : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ q ≤ D ∧ ∀ b ≥ 0, ∀ j : ℕ,
      log 2 + loss d b + 128 * 4^j + ρ*b ≤ log c + parameter D b j / 16 := by
  let U := log 2 - log (1-exp (-(2*d))) - log c
  let D := max 1 (max q (16 * (|U| + |d+ρ| + 128)))
  refine ⟨D,le_max_left ..,le_trans (le_max_left ..) (le_max_right ..),?_⟩
  intro b hb j
  let W := (1+b)*4^j
  have hw : 1+b ≤ W := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hw1 : 1 ≤ W := by linarith
  have hw2 : (4:ℝ)^j ≤ W := le_mul_of_one_le_left (by positivity) (by linarith)
  have hu : U ≤ |U| * W := (le_abs_self U).trans (le_mul_of_one_le_right (abs_nonneg _) hw1)
  have hv : (d+ρ)*b ≤ |d+ρ| * W :=
    mul_le_mul (le_abs_self _) (by linarith) hb (abs_nonneg _)
  have hD : 16*(|U|+|d+ρ|+128) ≤ D := le_trans (le_max_right ..) (le_max_right ..)
  have hd := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hw1)
  rw [parameter,mul_assoc,loss]
  change _ ≤ log c + D * W / 16
  unfold U at hu hd
  linarith only [hd,hu,hv,hw2]

theorem exponent (hd : 0 < d) (hc : 0 < c) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (j : ℕ) (he : log 2 + loss d b + 128 * 4^j + ρ*b ≤ log c + q / 16) :
    ρ*b - c*exp (q/16) ≤ -exp (loss d b + 128 * 4^j) := by
  let R := loss d b + 128*4^j
  have hR : 0 ≤ R := add_nonneg (loss_nonneg hd hb) (by positivity)
  have hh : log 2 + R + ρ*b ≤ log c + q / 16 := by unfold R; linarith only [he]
  have hp := Real.exp_le_exp.mpr hh
  rw [Real.exp_add,Real.exp_add,Real.exp_add (log c),Real.exp_log hc,Real.exp_log (by norm_num)] at hp
  have ht := Real.one_le_exp hR
  have hl := Real.add_one_le_exp (ρ*b)
  change ρ*b - c*exp (q/16) ≤ -exp R
  nlinarith only [hp,ht,hl,mul_le_mul_of_nonneg_right ht (Real.exp_nonneg (ρ*b)),
    mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hρ hb)) (Real.exp_nonneg R)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
