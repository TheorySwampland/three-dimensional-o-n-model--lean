module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real trace of a short angular Fourier series

The height estimate is needed only at N⁸. Every nonconstant mode
loses at least four times that height. This pays for the common weight
used to control configurations with close projections.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Real (exp)

variable {N b L : ℝ} {k : ℤ} {a : ℤ → ℂ}

def band (N : ℝ) : Finset ℤ := Finset.Icc (-⌊N^2⌋) ⌊N^2⌋

theorem zero_mem (N : ℝ) : 0 ∈ band N := by
  have hn : 0 ≤ ⌊N^2⌋ := Int.floor_nonneg.mpr (sq_nonneg N)
  exact Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hn, hn⟩

theorem card (N : ℝ) : ((band N).card : ℝ) ≤ 2 * N^2 + 1 := by
  have hn : 0 ≤ ⌊N^2⌋ := Int.floor_nonneg.mpr (sq_nonneg N)
  have he : ((band N).card : ℝ) = (⌊N^2⌋ : ℝ) + 1 - -(⌊N^2⌋ : ℝ) := by
    unfold band
    exact_mod_cast Int.card_Icc_of_le (-⌊N^2⌋) ⌊N^2⌋ (show -⌊N^2⌋ ≤ ⌊N^2⌋ + 1 by omega)
  rw [he]
  linarith only [Int.floor_le (N^2)]

def wave (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((4 * (k : ℂ) * θ) * Complex.I)

theorem wave_norm (k : ℤ) (θ : ℝ) : ‖wave k θ‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp

/-- The trigonometric sum with angular period π/2. -/
def series (N : ℝ) (a : ℤ → ℂ) (θ : ℝ) : ℂ := ∑ k ∈ band N, a k * wave k θ

def CoeffBound (N b L : ℝ) (a : ℤ → ℂ) : Prop :=
  ∀ k ∈ band N, ‖a k‖ * exp (4 * |(k : ℝ)| * b) ≤ exp L

/-- Approximation on real angles with an angle-independent weight. -/
def Trace (N : ℝ) (a : ℤ → ℂ) (F : ℝ → ℝ) : Prop :=
  ∃ w : ℝ, exp (-(64*N^7)) ≤ w ∧ ∀ θ : ℝ,
    ‖((w * F θ : ℝ) : ℂ) - series N a θ‖ ≤ exp (-(3*N^8))

theorem CoeffBound.nonzero (ha : CoeffBound N b L a) (hb : 0 ≤ b)
    (hk : k ∈ band N) (hk' : k ≠ 0) : ‖a k‖ ≤ exp (L - 4*b) := by
  have hi : (1 : ℝ) ≤ |(k : ℝ)| := by
    have ht : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr hk'; omega
    exact_mod_cast ht
  have h : 4 * b ≤ 4 * |(k : ℝ)| * b := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 4 by norm_num)) hb
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (norm_nonneg _)).trans (ha _ hk)

theorem CoeffBound.oscillation (ha : CoeffBound N b L a) (hb : 0 ≤ b) (θ φ : ℝ) :
    ‖series N a θ - series N a φ‖ ≤ (band N).card * (2 * exp (L - 4*b)) := by
  rw [series, series, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  rcases eq_or_ne i 0 with rfl | h
  · simp [wave, (Real.exp_pos _).le]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, wave_norm, wave_norm, mul_one, two_mul]
  exact add_le_add (ha.nonzero hb hi h) (ha.nonzero hb hi h)

private theorem count (hN : 2000 ≤ N) :
    2 + 2 * ((band N).card : ℝ) ≤ exp (N^7) := by
  have h : 1 ≤ N := by linarith only [hN]
  have hp : 2000 * N^2 ≤ N^7 := by
    calc
      _ ≤ N * N^2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
      _ = N^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ h (by decide)
  linarith only [hp, one_le_pow₀ (n := 2) h, card N, Real.add_one_le_exp (N^7)]

private theorem absorb (hN : 2000 ≤ N) :
    2 * exp (-(3*N^8)) + ((band N).card : ℝ) * (2 * exp (N^8 + N^7 - 4 * N^8)) ≤
      exp (-(64*N^7)) * exp (-(2*N^8)) := by
  have hp : 0 ≤ N^7 := by positivity
  have he : exp (-(3*N^8)) ≤ exp (N^8 + N^7 - 4 * N^8) :=
    Real.exp_le_exp.mpr (by linarith only [hp])
  refine (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two) le_rfl).trans ?_
  rw [← mul_assoc ((band N).card : ℝ), ← add_mul, mul_comm ((band N).card : ℝ)]
  refine (mul_le_mul_of_nonneg_right (count hN) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hN hp, hp]

theorem Trace.close {F : ℝ → ℝ} (hf : Trace N a F) (hN : 2000 ≤ N)
    (ha : CoeffBound N (N^8) (N^8 + N^7) a) (θ φ : ℝ) :
    |F θ - F φ| ≤ exp (-(2*N^8)) := by
  obtain ⟨w, hw, he⟩ := hf
  have hw' := (Real.exp_pos _).trans_le hw
  apply le_of_mul_le_mul_left _ hw'
  rw [← abs_of_pos hw', ← abs_mul, mul_sub, ← Real.norm_eq_abs, ← Complex.norm_real,
    Complex.ofReal_sub, abs_of_pos hw']
  refine le_trans ?_ ((absorb hN).trans
    (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le))
  have hd := ha.oscillation (by positivity) θ φ
  have hh := norm_sub_le_norm_sub_add_norm_sub ((w * F θ : ℝ) : ℂ) (series N a θ)
    ((w * F φ : ℝ) : ℂ)
  have hh' := norm_sub_le_norm_sub_add_norm_sub (series N a θ) (series N a φ)
    ((w * F φ : ℝ) : ℂ)
  rw [norm_sub_rev (series N a φ)] at hh'
  linarith only [he θ, he φ, hd, hh, hh']

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
