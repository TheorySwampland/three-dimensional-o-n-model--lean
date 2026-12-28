module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Periodic

/-! Choose an even moment before subdividing the window. Positive
growth of the actual charge-two susceptibility makes the subwindow
term a contraction in this moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Decay.Radial (card_box)

variable {ν : State} {δ A : ℝ} {m p k i : ℕ}

def charge (ν : State) (j : ℕ) := Charge.mass ν (2^j)

def cost (p k : ℕ) := childPrice p * (3 * (2:ℝ)^(k+1))^3

theorem degree (hδ : 0 < δ) :
    ∃ m p : ℕ, 2 ≤ m ∧ Even m ∧ 4 ≤ δ * m ∧ m ≤ p ∧ CanExtract m p := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4/δ)
  obtain ⟨p,hp,he⟩ := extraction (n+1+(n+1))
  refine ⟨n+1+(n+1),p,by omega,⟨n+1,rfl⟩,?_,hp,he⟩
  exact ((div_lt_iff₀' hδ).mp hn).le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hδ.le)

theorem charge_power (hν : IsFreeBoundaryState betaChi ν) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hm : 4 ≤ δ * m)
    (i k : ℕ) :
    charge ν i ^ m ≤ (A^m / ((2:ℝ)^k)^4) * charge ν (i+k) ^ m := by
  have ht := hy (i+k) _ (by positivity : 0 < (2:ℕ)^i)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  rw [show ((↑((2:ℕ)^i) : ℝ)/↑((2:ℕ)^(i+k))) = (1 : ℝ)/2^k by
    push_cast; rw [pow_add]; field_simp] at ht
  have h₁ : (((1 / (2:ℝ)^k) ^ δ)^m) ≤ 1/((2:ℝ)^k)^4 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    refine (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two)) hm).trans_eq ?_
    norm_num [Real.rpow_ofNat,div_pow]
  refine (pow_le_pow_left₀ (Charge.mass_pos hν _).le ht m).trans ?_
  rw [mul_pow,mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Charge.mass_pos hν _).le _)
  rw [div_eq_mul_one_div (A^m)]
  exact mul_le_mul_of_nonneg_left h₁ (pow_nonneg (zero_le_one.trans hA) _)

theorem contraction (hν : IsFreeBoundaryState betaChi ν) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hm : 4 ≤ δ * m)
    (p : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ i : ℕ,
      cost p k * charge ν i ^ m ≤ 1/2 * charge ν (i+k) ^ m := by
  have hP : 0 ≤ childPrice p := by unfold childPrice; positivity
  have hA' := zero_le_one.trans hA
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 + 2*216 * childPrice p * A^m)
    (by norm_num : (1:ℝ) < 2)
  have hk₁ : 0 < k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hk
    exact hk.not_ge (le_add_of_nonneg_right (by positivity))
  refine ⟨k,hk₁,fun i => ?_⟩
  refine (mul_le_mul_of_nonneg_left (charge_power hν hA hy hm i k)
    (by unfold cost; positivity : 0 ≤ cost p k)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Charge.mass_pos hν _).le _)
  unfold cost
  rw [pow_succ (2:ℝ) k]
  field_simp
  linarith only [hk]

theorem volume_price (hν : IsFreeBoundaryState betaChi ν) {o : Site} {F : Finset Site}
    (hf : Four.Fits F o i) :
    (F.card:ℝ) * amplitude ν (2^i) ^ 2 ≤ 216 * 125 * charge ν i := by
  have hv : ((2:ℝ)^i)^3 ≤ ((box (2^i)).card:ℝ) := by
    rw [card_box,Nat.cast_pow,Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [show 0 < (2:ℝ)^i by positivity]) 3
  have ht : amplitude ν (2^i) ^ 2 ≤ 125 * charge ν i / ((2:ℝ)^i)^3 := by
    rw [amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _),mul_div_assoc]
    exact (Charge.axial_upper hν _).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Charge.mass_pos hν _).le (by positivity) hv) (by norm_num))
  exact (mul_le_mul hf.volume ht (sq_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem child_cost {C : ℝ} (hC : 0 ≤ C)
    (ht : cost p k * charge ν i ^ m ≤ 1/2 * charge ν (i+k) ^ m)
    (g : (Fin 3 → Fin (3*2^(k+1))) → ℝ) (hg : ∀ z, g z ≤ C * charge ν i ^ m) :
    childPrice p * ∑ z, g z ≤ (C/2) * charge ν (i+k) ^ m := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun z _ => hg z)
    (by unfold childPrice; positivity : 0 ≤ childPrice p)).trans ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  have hl := mul_le_mul_of_nonneg_left ht hC
  unfold cost at hl
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
