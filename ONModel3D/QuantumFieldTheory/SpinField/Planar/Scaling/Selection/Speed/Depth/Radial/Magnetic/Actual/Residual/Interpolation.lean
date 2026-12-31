module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A polynomial tail price is compatible with any strictly smaller
power of the small scale. The positive exponential rate may depend
on both powers and the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Finset Reference
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays layer_size canon)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE layer_decay)
open Chain.Scale.Report.Gain.Carrier.Tier (Slim step_lp)
open Real (exp)
open scoped Classical

variable {a b d M y c : ℝ}

theorem interpolate (hd : 0 < d) (h : b < a) (M : ℝ) :
    ∃ c > (0:ℝ), ∀ {y : ℝ}, 0 < y → y ≤ 1 → ∀ n : ℕ, ∀ x : ℝ,
      x ≤ 2*y^a → x ≤ y^(-M)*exp (-(d*n)) → x ≤ 2*y^b*exp (-(c*n)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((M+b)/(a-b))
  have ht : b ≤ -M + (a-b)*N := by
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hN]
  let c := d/((N:ℝ)+1)
  refine ⟨c,by unfold c; positivity,?_⟩
  intro y hy hy' n x hx hx'
  let r := exp (-(c*n))
  have hr : 0 < r := Real.exp_pos _
  rcases le_total (y^(a-b)) r with h|h
  · refine hx.trans ?_
    calc
      _ = 2*y^b*y^(a-b) := by rw [mul_assoc,← Real.rpow_add hy,show b + (a-b) = a by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have he : exp (-(d*n)) = r^N*r := by
    rw [← pow_succ]
    unfold r c
    rw [← Real.exp_natCast_mul,Nat.cast_add,Nat.cast_one]
    congr 1
    field_simp
  rw [he,← mul_assoc] at hx'
  refine hx'.trans (mul_le_mul_of_nonneg_right ?_ hr.le)
  calc
    _ ≤ y^(-M)*(y^(a-b))^N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le h _) (by positivity)
    _ ≤ y^b := by
      rw [← Real.rpow_mul_natCast hy.le,← Real.rpow_add hy]
      exact Real.rpow_le_rpow_of_exponent_ge hy hy' ht
    _ ≤ _ := le_mul_of_one_le_left (by positivity) one_le_two

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {X : Hilbert p}
    {H : Update.Layers A} {k : ℕ}

theorem smooth (hd : 0 < d) (h : b < a) (M : ℝ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} {H : Update.Layers A} {k : ℕ} {y : ℝ},
      0 < y → y ≤ 1 → Decays p k d (y^(-M)) H →
      (∀ n, layer_size p k H n ≤ 2*y^a) → Decays p k c (C*y^b) H := by
  obtain ⟨c,hc,hc'⟩ := interpolate hd h M
  have he : 0 < 1-exp (-(c/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hc)))
  refine ⟨c/2,half_pos hc,2*(1-exp (-(c/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ p H k y hy hy' hv hs
  rw [mul_right_comm]
  exact Update.Field.geometric hc fun r => hc' hy hy' r _ (hs r) (layer_decay hv r)

theorem smooth_canon (hd : 0 < d) (h : b < a) (M : ℝ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {X : Hilbert p} {k : ℕ} {y : ℝ},
      0 < y → y ≤ 1 → 1 ≤ k → Slim hp k d (y^(-M)) X → NormLE p k (y^a) X →
      Decays p k c (C*y^b) (canon hp X) := by
  obtain ⟨c,hc,hc'⟩ := interpolate hd h M
  have he : 0 < 1-exp (-(c/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hc)))
  refine ⟨c/2,half_pos hc,2*exp c*(1-exp (-(c/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ p hp X k y hy hy' hk hv hs
  have h₀ : Slim hp k c (2*y^b) X := by
    refine ⟨hs.mono ((Real.rpow_le_rpow_of_exponent_ge hy hy' h.le).trans
      (le_mul_of_one_le_left (by positivity) one_le_two)),fun n => ?_⟩
    apply hc' hy hy' n _ _ (hv.step n)
    rw [two_mul]
    exact (step_lp hk hs n (n+1) (hp := hp)).2
  rw [mul_right_comm,mul_right_comm 2]
  exact h₀.decays hk hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
