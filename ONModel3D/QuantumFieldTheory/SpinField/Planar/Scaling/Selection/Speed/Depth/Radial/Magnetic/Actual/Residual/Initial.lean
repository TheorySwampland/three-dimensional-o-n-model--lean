module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a single comparison at index zero the cubic budget bounds
each layer separately. Express its polynomial price and gain using
only the initial detector scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Finset Reference Meet
open Chain.Scale.Report (gap distance strong)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Real (exp log)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {a w : ℕ → ℝ} {m b k : ℕ} {K : Channel b A} {v : Letters A}
    {p q : ℕ → ℤ → Letters A} {D : Detector A X} {κ r L : ℝ}

open Chain.Scale.Report
open Chain.Scale.Report.Gain.Carrier (Decays layer_size)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed Modulo)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Update (Layers)

variable {u : ℕ} {d C y z P : ℝ} {Q : Letters A} {G : Layers A}

def Estimate (hh : Homogeneous Q) (k : ℕ) (d D b B : ℝ) (V : Layers A) : Prop :=
  ∃ H : Layers A, Decays Q (2*k) d D H ∧
    (∀ n, layer_size Q (2*k) H n ≤ B) ∧
    Shifts hh (2*k) b (27*D) (summed Q V - summed Q H)

set_option maxHeartbeats 800000 in
theorem estimate (hh : Homogeneous Q) (hk : 1 ≤ k) (hd : 0 < d)
    (hy : 0 < y) (hy' : y ≤ 1) (hz : y ≤ z) (hz' : z ≤ y^((1:ℝ)/2))
    (hC : 0 < C) (hp : P ≤ z)
    (h : ∃ H : Layers A, Decays Q (2*k) d ((z^((1:ℝ)/2))^(-(u:ℝ))) H ∧
      Modulo hh k 27 d ((z^((1:ℝ)/2))^(-(u:ℝ))) G H ∧
      ∀ M : ℕ, ∑ j ∈ range M, (1+(j:ℝ))^3*layer_size Q (2*k) H j ≤
        C*(P+(z^((1:ℝ)/2))^((3:ℝ)/2))) :
    Estimate hh k d (y^(-(u:ℝ))) d (2*C*y^((1:ℝ)/4)) G := by
  obtain ⟨H,hd',hm,hb⟩ := h
  have hz₀ := hy.trans_le hz
  have hz₁ : z ≤ 1 := hz'.trans (Real.rpow_le_one hy.le hy' (by norm_num))
  have h₀ : z ≤ z^((1:ℝ)/2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz₀ hz₁
      (by norm_num : (1:ℝ)/2 ≤ 1)
  have h₁ : z^((1:ℝ)/2) ≤ y^((1:ℝ)/4) := by
    refine (Real.rpow_le_rpow hz₀.le hz' (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    rw [← Real.rpow_mul hy.le]
    norm_num
  have h₂ : (z^((1:ℝ)/2))^((3:ℝ)/2) ≤ z^((1:ℝ)/2) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (Real.rpow_pos_of_pos hz₀ ((1:ℝ)/2)) (Real.rpow_le_one hz₀.le hz₁ (by norm_num))
      (by norm_num : (1:ℝ) ≤ 3/2)
  have hv := Real.rpow_le_rpow_of_nonpos hy (hz.trans h₀) (neg_nonpos.mpr (Nat.cast_nonneg u))
  refine ⟨H,hd'.mono le_rfl le_rfl hv,fun n => ?_,?_⟩
  · have hl (i : ℕ) : 0 ≤ layer_size Q (2*k) H i := MeasureTheory.lpNorm_nonneg
    refine (le_mul_of_one_le_left (hl n) (one_le_pow₀
      (le_add_of_nonneg_right (Nat.cast_nonneg n)) (n := 3))).trans ?_
    refine (single_le_sum (f := fun j : ℕ => (1+(j:ℝ))^3*layer_size Q (2*k) H j)
      (fun i _ => mul_nonneg (by positivity) (hl i)) (mem_range.mpr (Nat.lt_succ_self n))).trans
      ((hb _).trans ?_)
    rw [mul_comm 2,mul_assoc C 2,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hp.trans (h₀.trans h₁)) (h₂.trans h₁)) hC.le
  have hs := Shifts.of_modulo hd hk hd'.nonneg hm
  rw [Nat.cast_ofNat] at hs
  exact hs.mono le_rfl le_rfl (mul_le_mul_of_nonneg_left hv (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
