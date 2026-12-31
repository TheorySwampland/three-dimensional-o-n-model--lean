module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Transfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial dependence on the logarithm of the inverse success
probability gives a uniform bound with an exponentially small
remainder. The exponent of the polynomial can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

open Corner.Mix (Together)
open Read.Mix (expect_smul)
variable {U V : H →L[ℂ] H} {r P : ℝ} {F : H → ℝ}

open Real (log exp)
variable {m : ℕ} {s u v : ℝ}

def Polynomial (M : VonNeumannAlgebra H) (Ω : H) (F : H → ℝ) (P : ℝ) (m : ℕ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → ∀ Y ∈ M.commutant, ‖Y‖ ≤ exp s → ‖Y Ω‖ = 1 → |F (Y Ω)| ≤ P * s^m

def loss (s : ℝ) (m : ℕ) := (4*s)^m + m.factorial

theorem loss_pos (hs : 1 ≤ s) (m : ℕ) : 0 < loss s m := by
  have hs' := zero_lt_one.trans_le hs
  unfold loss
  positivity

theorem Affine.zero (h : Affine M Ω F) : F 0 = 0 := by
  have hh := h.scale (show Prepared M Ω 0 from ⟨0,zero_mem _,rfl⟩) 2 two_pos
  rw [smul_zero] at hh
  linarith only [hh]

private theorem excess (hs : 1 ≤ s) (hu : 0 < u) (hv : 0 < v) (m : ℕ) :
    u^2 * (max (4*s) (log (v/u)))^m ≤ loss s m * (u^2 + (exp (-s))^4 * v^2) := by
  have hs' := zero_lt_one.trans_le hs
  have hv' : 0 < v/u := div_pos hv hu
  rcases le_total (log (v/u)) (4*s) with h|h
  · rw [max_eq_left h,mul_comm]
    exact mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _) (loss_pos hs _).le
  rw [max_eq_right h]
  have ht := (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ ((by positivity : 0 < 4*s).le.trans h) m)
  rw [Real.exp_log hv'] at ht
  have he : u^2 * (v/u) ≤ (exp (-s))^4 * v^2 := by
    have hg : exp (4*s) ≤ v/u := by simpa only [Real.exp_log hv'] using Real.exp_le_exp.mpr h
    have hh : u ≤ (exp (-s))^4 * v := by
      rw [← Real.exp_natCast_mul,show (4:ℕ)*(-s) = -(4*s) by push_cast; ring,Real.exp_neg,
        inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
      exact (le_div_iff₀ hu).mp hg
    refine le_trans (b := u*v) (le_of_eq (by field_simp)) ?_
    simpa only [mul_assoc,sq] using mul_le_mul_of_nonneg_right hh hv.le
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg u)).trans ?_
  rw [← mul_assoc,mul_comm _ (m.factorial:ℝ)]
  exact mul_le_mul (le_add_of_nonneg_left (by positivity : 0 ≤ (4*s)^m))
    (he.trans (le_add_of_nonneg_left (sq_nonneg _))) (by positivity) (loss_pos hs _).le

theorem Polynomial.price (h : Polynomial M Ω F P m) (ha : Affine M Ω F) (hp : 0 ≤ P)
    (hs : 1 ≤ s) : Price M Ω F (P * loss s m) (exp (-s)) := by
  intro Y hY
  by_cases hy : Y Ω = 0
  · rw [hy,ha.zero,abs_zero]
    have := loss_pos hs m
    positivity
  let u := ‖Y Ω‖
  let v := ‖Y‖
  have hu : 0 < u := norm_pos_iff.mpr hy
  have hv : 0 < v := norm_pos_iff.mpr (by rintro hh; rw [hh] at hy; exact hy rfl)
  let z := max (4*s) (log (v/u))
  have hz : 1 ≤ z := le_trans (by linarith only [hs] : 1 ≤ 4*s) (le_max_left ..)
  let A := ((u⁻¹:ℝ):ℂ) • Y
  have hA : A ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
  have hn : ‖A‖ ≤ exp z := by
    have he := Real.exp_le_exp.mpr (le_max_right (4*s) (log (v/u)))
    rw [Real.exp_log (div_pos hv hu)] at he
    rw [show A = ((u⁻¹:ℝ):ℂ) • Y from rfl,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hu.le),inv_mul_eq_div]
    exact he
  have h₁ : ‖A Ω‖ = 1 := by
    rw [show A Ω = ((u⁻¹:ℝ):ℂ) • Y Ω from rfl,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
    exact inv_mul_cancel₀ hu.ne'
  have he : F (Y Ω) = u^2 * F (A Ω) := by
    rw [← ha.scale ⟨_,hA,rfl⟩ _ hu,show A Ω = ((u⁻¹:ℝ):ℂ) • Y Ω from rfl,smul_smul,
      ← Complex.ofReal_mul,mul_inv_cancel₀ hu.ne',Complex.ofReal_one,one_smul]
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (h z hz A hA hn h₁) (sq_nonneg u)).trans ?_
  rw [mul_left_comm,mul_assoc P]
  exact mul_le_mul_of_nonneg_left (excess hs hu hv m) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
