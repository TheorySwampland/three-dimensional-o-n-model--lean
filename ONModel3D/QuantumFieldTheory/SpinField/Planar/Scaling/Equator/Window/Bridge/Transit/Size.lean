module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Unit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select an intermediate dyadic spacing. Its ratio to the outer
radius is controlled independently of the lattice spacing at which
the candidate experiment is performed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Ramp (Gap)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P N η γ : ℝ}
    {d i R j : ℕ} {c : Site} {D : Finset Site}

theorem width_lower (g : Gap c R D) (hp : 0 < P) (hw : 1/g.width ≤ P)
    (hr : P^4 ≤ (R:ℝ)/2^j) :
    P^3*2^j ≤ g.width*R := by
  have hw' := (div_le_iff₀ g.width_pos).mp hw
  have hr' := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp hr
  calc
    _ ≤ P^3*2^j * (P*g.width) := le_mul_of_one_le_right (by positivity) hw'
    _ = g.width * (P^4*2^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' g.width_pos.le


theorem levels_le (g : Gap c R D) (hp : 32 ≤ P) (hw : 1/g.width ≤ P)
    (hr : P^4 ≤ (R:ℝ)/2^j) :
    P^3 ≤ 32 * (levels g (2^j):ℝ) ∧ 1 ≤ (levels g (2^j):ℝ) := by
  have h₁ : 1 ≤ P := by linarith only [hp]
  have h₂ : 32 ≤ P^3 := hp.trans (le_self_pow₀ h₁ (by decide : (3:ℕ) ≠ 0))
  have h₃ := width_lower g (zero_lt_one.trans_le h₁) hw hr
  have h₄ : P^3 / 16 ≤ g.width*R / (16*2^j) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [h₃]
  unfold levels
  rw [Nat.cast_pow,Nat.cast_two]
  have h₅ := Nat.lt_floor_add_one (g.width*R / (16*2^j))
  constructor <;> linarith only [h₂,h₄,h₅]

theorem spacing (g : Gap c R D) (hη₀ : 0 < η) (hη : η ≤ 1) (hγ : 100*γ ≤ η)
    (hn : 1 ≤ N) (hr : (R:ℝ)/2^i = N) (hw : 1/g.width ≤ N^γ)
    (he : N^(η/16) = P) (hp : 32 ≤ P) (hd : 16*2^d ≤ P) :
    ∃ j : ℕ, P^4 ≤ (R:ℝ)/2^j ∧ (R:ℝ)/2^j ≤ 2*P^4 ∧
      16*(2:ℝ)^(j+d) ≤ g.width*R ∧
      P^3 ≤ 32 * (levels g (2^j):ℝ) ∧ 1 ≤ (levels g (2^j):ℝ) := by
  have hp' : 1 ≤ P := by linarith only [hp]
  have hw' : 1/g.width ≤ P :=
    hw.trans ((Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hγ,hη₀] :
      γ ≤ η/16)).trans_eq he)
  have hR : N ≤ R := hr.symm.le.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
  have hN : P^4 ≤ N := by
    rw [← he,← Real.rpow_mul_natCast (zero_le_one.trans hn)]
    exact Real.rpow_le_self_of_one_le hn (by norm_num; linarith only [hη])
  obtain ⟨j,hj,hj'⟩ := Ramp.choose_ratio (by positivity : 0 < P^4) (hN.trans hR)
  refine ⟨j,hj,hj'.le,?_,levels_le g hp hw' hj⟩
  rw [add_comm j,pow_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hd.trans (le_self_pow₀ hp' (by decide : (3:ℕ) ≠ 0)))
    (by positivity)).trans (width_lower g (zero_lt_one.trans_le hp') hw' hj)

theorem scale_unit (hν : IsFreeBoundaryState betaChi ν) (hj : 2^j ≤ R) :
    Mesh.unit ν R ≤ ((R:ℝ)/2^j)^3 * Mesh.unit ν (2^j) := by
  unfold Mesh.unit
  refine (mul_le_mul_of_nonneg_left (NonGaussian.Qualification.amplitude_antitone hν hj)
    (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_two]
  field_simp

theorem cutoff (hν : IsFreeBoundaryState betaChi ν) (hn : 1 ≤ N)
    (he : N^(η/16) = P) (hp : 32 ≤ P) (hj : 2^j ≤ R)
    (hu : (R:ℝ)/2^j ≤ 2*P^4) :
    1/P/Mesh.unit ν (2^j) * (Mesh.unit ν R/N^η) ≤ 1 := by
  have hp' : 1 ≤ P := by linarith only [hp]
  have hΓ := Mesh.unit_pos hν (s := 2^j) (one_le_pow₀ one_le_two)
  have hN : N^η = P^16 := by
    rw [← he,← Real.rpow_mul_natCast (zero_le_one.trans hn)]
    congr 1
    norm_num
  rw [hN,div_mul_div_comm,div_le_one (by positivity),div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (by positivity)]
  refine (scale_unit hν hj).trans ?_
  have h : ((R:ℝ)/2^j)^3 ≤ P^17 := by
    refine (pow_le_pow_left₀ (by positivity) hu 3).trans ?_
    have h₁ := le_self_pow₀ hp' (by decide : (5:ℕ) ≠ 0)
    linarith only [mul_le_mul_of_nonneg_left (show 8 ≤ P^5 by linarith only [hp,h₁])
      (show 0 ≤ P^12 by positivity)]
  exact (mul_le_mul_of_nonneg_right h hΓ.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
