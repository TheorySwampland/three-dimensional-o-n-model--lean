module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a fixed integer multiple of the index selecting the annulus, the gain in the fine-scale tail absorbs every loss from the collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Cap.Window (Measurement)
open Cap.Reservoir (Charts)
open Cap.Pass (coefficient)
open Section (charge)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {y Ω : H}
    {B : VonNeumannAlgebra H} {U : Motion H}
    {K : Submodule ℂ H} {s a b r u C q l A R t γ κ : ℝ}
    {N S T E : Set ℂ} {p : ℂ} {n j m : ℕ}

variable {L : ℝ}

def ratio (γ : ℝ) : ℝ := (1/2:ℝ)^γ

theorem ratio_pos (γ : ℝ) : 0 < ratio γ :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem ratio_lt (hγ : 0 < γ) : ratio γ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hγ

theorem step_ratio (ht : 0 < t) (γ : ℝ) (n : ℕ) :
    (step t (n+1))^γ = (t/2)^γ * (ratio γ)^n := by
  have hd : step t (n+1) = (t/2)*(1/2)^n := by
    rw [step,pow_succ,div_pow,one_pow]
    field_simp
  have hu : (0:ℝ) ≤ 1/2 := by norm_num
  rw [hd,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hu,mul_comm (n:ℝ),Real.rpow_mul_natCast hu,ratio]

theorem step_inverse (ht : 0 < t) (q : ℝ) (N : ℕ) :
    (1/step t N)^q = (1/t)^q * ((2:ℝ)^q)^N := by
  have hd : 1/step t N = 1/t*2^N := by rw [step]; field_simp
  have hu : (0:ℝ) ≤ 2 := zero_le_two
  rw [hd,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hu,mul_comm (N:ℝ),Real.rpow_mul_natCast hu]

def factor (t L C q γ : ℝ) :=
  L*Boundary.multiplier 40 40 * C * (1/t)^q * (t/2)^γ

theorem tail (ht : 0 < t) (hγ : 0 < γ) (L C q : ℝ) (N j : ℕ) :
    Reservoir.tail L t (j*N) (budget C γ q t N) =
      factor t L C q γ * (((2:ℝ)^q)*(ratio γ)^j)^N * (1-ratio γ)⁻¹ := by
  have hg := tsum_geometric_of_lt_one (ratio_pos γ).le (ratio_lt hγ)
  rw [Reservoir.tail,← hg,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hm : step t (n+j*N+1) ≤ step t (n+j*N) := by
    rw [Dyadic.half]
    linarith only [Dyadic.pos ht (n+j*N)]
  rw [min_eq_right hm,budget,Dyadic.cost,mul_div_cancel_right₀ _ (Dyadic.pos ht _).ne',
    step_ratio ht,step_inverse ht,pow_add,pow_mul (ratio γ) j N,mul_pow,factor]
  ring

theorem choice (ht : 0 < t) (hγ : 0 < γ) (hL : 0 ≤ L) (hC : 0 ≤ C) (q : ℝ) :
    ∃ j : ℕ, 8 ≤ j ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ,
      Reservoir.tail L t (j*N) (budget C γ q t N) ≤ D*(1/2:ℝ)^N := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos γ).le (ratio_lt hγ)).const_mul
    ((2:ℝ)^q)
  rw [mul_zero] at hh
  obtain ⟨j,hj,hp⟩ := ((eventually_ge_atTop 8).and
    (hh.eventually_lt_const (by norm_num : (0:ℝ)<1/2))).exists
  have he : 0 ≤ factor t L C q γ := by
    have hm := Boundary.multiplier_pos 40 40
    unfold factor
    positivity
  have hd : 0 ≤ (1-ratio γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (ratio_lt hγ).le)
  refine ⟨j,hj,_,mul_nonneg he hd,fun N => ?_⟩
  rw [tail ht hγ,mul_right_comm]
  have h₀ := ratio_pos γ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp.le _) (mul_nonneg he hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
