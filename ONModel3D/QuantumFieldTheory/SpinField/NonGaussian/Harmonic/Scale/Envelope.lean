module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale.Price

/-! Pay the same subquadratic exponent for the axial two-point function at a given radius and for the charge envelope two dyadic levels below it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale

open Filter MeasureTheory Threshold
open Qualification (amplitude amplitude_pos)
open Long.Profile (gain Selected Bounds)
variable {ι : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {x : ι → Site} {R r i j v : ℕ} {t δ ε C ρ γ η : ℝ}

variable {A H : ℝ}

def envelope (A C ε γ : ℝ) := 4 * (1+C) * A * (8/ε)^γ

theorem envelope_pos (hA : 0 < A) (hC : 0 < C) (he : 0 < ε) (γ : ℝ) :
    0 < envelope A C ε γ := by unfold envelope; positivity

theorem price (hν : IsFreeBoundaryState betaChi ν) (hA : 0 < A) (hC : 0 < C)
    (he : 0 < ε) (hg : 0 ≤ γ)
    (hb : Bounds ν ρ γ A v j) (hc : Bounds ν ρ γ A v (j+2))
    (hj : (2:ℝ)^(j+2) ≤ (8/ε)*(H/t)) :
    let K := envelope A C ε γ * (H/t)^γ
    4*axial ν (2^(v-j)) ≤ K*axial ν (2^v) ∧
    4*(C*amplitude ν ((2^(v-j))/4)) ≤ K*amplitude ν (2^v) := by
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(j+2)) hj hg
  rw [Real.mul_rpow (by positivity) (nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ (2:ℝ)^(j+2)).trans hj) (by positivity : 0 < 8/ε)),
    ← Real.rpow_natCast_mul (by norm_num)] at hp
  have hu : (2:ℝ)^(γ*j) ≤ (2:ℝ)^((↑(j+2:ℕ):ℝ)*γ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by
      rw [mul_comm γ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right j 2) hg)
  have hr : 2^(v-j)/4 = (2:ℕ)^(v-(j+2)) := by
    have hv := hc.depth
    rw [show v-j = v-(j+2)+2 by omega,pow_add]
    exact Nat.mul_div_cancel _ (by decide : 0 < (4:ℕ))
  have hm := (Long.Range.self_le_dyadicWeight (amplitude ν) ρ (v-(j+2))).trans hc.charged
  rw [mul_comm γ] at hm
  dsimp only [envelope]
  rw [hr]
  constructor
  · refine (mul_le_mul_of_nonneg_left hb.magnetic (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (axial_pos hν _).le
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC] : (4:ℝ) ≤ 4*(1+C)) hA.le)
      (by positivity : 0 ≤ (2:ℝ)^(γ*j))).trans ?_
    rw [mul_assoc (4*(1+C)*A)]
    exact mul_le_mul_of_nonneg_left (hu.trans hp) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hC.le)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  simp only [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (amplitude_pos hν _).le
  rw [mul_assoc (4*(1+C)*A)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [] : 4*C ≤ 4*(1+C)) hA.le)
    hp (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Scale
end
