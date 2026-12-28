module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Witness

/-! An odd number of ordinary occupation marks, together with one
distinguished mark, incurs one extra second-harmonic factor. Choosing
the degree after the record exponent makes the scale sum convergent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

open NonGaussian NearLeg
open Collision.Fusion (B)
open StatisticalMechanics.PhaseDiagram

structure Degree (ρ : ℝ) where
  n : ℕ
  odd : Odd n
  two : 2 ≤ n
  q : ℝ
  count : q * n = ρ * ((n:ℝ)+1)
  gap : 3 < (3-q) * n

variable {ρ C : ℝ}

theorem degree (hρ : ρ < 3) : Nonempty (Degree ρ) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((3+ρ)/(3-ρ))
  let n := k+k+3
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by unfold n; omega)
  let q := ρ * ((n:ℝ)+1) / n
  have he : q * n = ρ * ((n:ℝ)+1) := div_mul_cancel₀ _ hn.ne'
  refine ⟨⟨n,⟨k+1,by unfold n; omega⟩,by unfold n; omega,q,he,?_⟩⟩
  have h := (div_lt_iff₀ (sub_pos.mpr hρ)).mp
    (hk.trans_le (Nat.cast_le.mpr (by unfold n; omega : k ≤ n)))
  linarith only [he,h]

theorem Degree.power (p : Degree ρ) {r : ℝ} (hr : 0 ≤ r) :
    (r^ρ)^(p.n+1) = (r^p.q)^p.n := by
  rw [← Real.rpow_mul_natCast hr,← Real.rpow_mul_natCast hr,Nat.cast_add,Nat.cast_one,p.count]

theorem Degree.negative (p : Degree ρ) {r : ℝ} (hr : 0 ≤ r) :
    (r^(-ρ))^(p.n+1) = (r^(-p.q))^p.n := by
  rw [← Real.rpow_mul_natCast hr,← Real.rpow_mul_natCast hr,
    Nat.cast_add,Nat.cast_one,neg_mul,neg_mul,p.count]

theorem Degree.wider (p : Degree ρ) (hρ : 0 ≤ ρ) : ρ ≤ p.q := by
  have hn : 0 < p.n := by have := p.two; omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (p.n:ℝ))
  rw [p.count]
  linarith only [hρ]

theorem Degree.floor (p : Degree ρ) (hρ : 0 ≤ ρ) (hC : 0 < C) :
    ∃ d > (0:ℝ), ∀ (β : Band) (j : ℕ),
      Charge.Regular (B (XY.freeState β)) (-ρ) C (2^j) →
      d ≤ (↑(2^j:ℕ):ℝ)^p.q * B (XY.freeState β) (2^j) := by
  let e := Critical.Drop.axial (XY.freeState (betaChi / 2)) 1 ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  refine ⟨e/C,by positivity,fun β j hr => ?_⟩
  have hν := Return.Active.band β
  rw [div_le_iff₀' hC,Nat.cast_pow,Nat.cast_two]
  have h : e ≤ B (XY.freeState β) 1 := Ratio.floor β.property le_rfl
  refine ((h.trans (budget_floor _ ρ j)).trans (budget_regular hr)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      (p.wider hρ)) (hν.amplitude_pos _).le) hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic
