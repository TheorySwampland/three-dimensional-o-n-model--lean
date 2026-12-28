module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! Only the history ending at R is used. Remove a smaller cube with
at most half the susceptibility and then use axial log convexity.
Even the estimate at a fixed multiple of R needs no information on
box sums beyond the original cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open MeasureTheory NonGaussian Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)
open Critical.Drop (Regular)

variable {p A : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R : ℕ}

theorem regular_positive (h : Regular ν) (R : ℕ) : 0 < boxSum ν R :=
  Critical.susceptibility_pos h.nonneg R

private theorem inner_upper (h : Regular ν) {K : ℕ}
    (hr : 1 ≤ r) (hrR : r ≤ R) (hk : R ≤ K*r) :
    axial ν r ≤ pointDecayConstant * (K : ℝ)^3 * boxDensity ν R := by
  have hp := regular_positive h R
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hm : (R : ℝ) ≤ K * (r : ℝ) := by exact_mod_cast hk
  refine (regular_upper h hr).trans ?_
  rw [boxDensity,boxDensity,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ pointDecayConstant_pos.le
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hg : boxSum ν r ≤ boxSum ν R := Critical.susceptibility_mono h.nonneg hrR
  exact (mul_le_mul hg (pow_le_pow_left₀ hy.le hm 3) (by positivity) hp.le).trans_eq
    (by ring)

private theorem inner_half (h : Regular ν) (hp : 1 ≤ p) (hA : 0 < A)
    (hr : 1 ≤ r) (hrR : 2*r ≤ R) (hsize : 4*A*r ≤ R)
    (he : Charge.Regular (boxSum ν) p A R) :
    boxSum ν (2*r) ≤ boxSum ν R / 2 := by
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs : A * (((2*r : ℕ) : ℝ) / R)^p ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (by positivity)
      ((div_le_one hR).mpr (Nat.cast_le.mpr hrR)) hp) hA.le).trans ?_
    rw [← mul_div_assoc,Nat.cast_mul,Nat.cast_ofNat,div_le_div_iff₀ hR two_pos]
    linarith only [hsize]
  exact (he _ (by omega) hrR).trans ((mul_le_mul_of_nonneg_right hs
    (regular_positive h R).le).trans_eq (by ring))

theorem restricted_multiple (L : ℕ) (hp : 1 ≤ p) (hA : 0 < A) :
    ∃ (r₀ : ℕ) (c : ℝ), 1 ≤ r₀ ∧ 0 < c ∧
      ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, Regular ν →
      ∀ {R : ℕ}, r₀ ≤ R → Charge.Regular (boxSum ν) p A R →
        c * boxDensity ν R ≤ axial ν (L*R) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (4*A))
  have h₂ : 2 ≤ N := by exact_mod_cast ((le_max_left ..).trans hN.le : (2 : ℝ) ≤ N)
  have h₀ : 0 < N := by omega
  have hC := pointDecayConstant_pos
  obtain ⟨c,hc,hs⟩ := regular_propagate (a := 1/54)
    (b := pointDecayConstant * (((2*N : ℕ) : ℝ)^3)) (by norm_num) (by positivity) (L*(2*N))
  refine ⟨N,c,h₀,hc,?_⟩
  intro ν h R hR he
  let r := R/N
  have hr : 1 ≤ r := Nat.div_pos hR h₀
  have h₁ : N*r ≤ R := Nat.mul_div_le R N
  have h₃ : 2*r ≤ R := (Nat.mul_le_mul_right _ h₂).trans h₁
  have h₄ : 4*A*r ≤ R :=
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hN.le)
      (Nat.cast_nonneg r)).trans (by exact_mod_cast h₁)
  have hk : R ≤ 2*N*r := by
    have hh : R % N < N := Nat.mod_lt _ h₀
    have ht : N ≤ N*r := Nat.le_mul_of_pos_right _ hr
    have hd : R%N + N*r = R := Nat.mod_add_div R N
    rw [mul_assoc]
    omega
  have hR' : 1 ≤ R := h₀.trans_le hR
  have hb : 0 < boxDensity ν R :=
    div_pos (regular_positive h R) (pow_pos (Nat.cast_pos.mpr hR') _)
  have hl := regular_shell h hR' h₃ (inner_half h hp hA hr h₃ h₄ he)
  refine (hs h hr hb (inner_upper h hr (by omega) hk) hl).trans ?_
  exact h.axial_antitone (by rw [mul_assoc]; exact Nat.mul_le_mul_left L hk)

theorem restricted_lower (hp : 1 ≤ p) (hA : 0 < A) :
    ∃ (r₀ : ℕ) (c : ℝ), 1 ≤ r₀ ∧ 0 < c ∧
      ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)}, Regular ν →
      ∀ {R : ℕ}, r₀ ≤ R → Charge.Regular (boxSum ν) p A R →
        c * boxDensity ν R ≤ axial ν R := by
  simpa only [one_mul] using restricted_multiple 1 hp hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
