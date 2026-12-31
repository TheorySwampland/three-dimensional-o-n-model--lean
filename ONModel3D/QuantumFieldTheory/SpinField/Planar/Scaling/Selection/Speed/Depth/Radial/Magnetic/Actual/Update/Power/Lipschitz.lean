module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Secant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform diagonal estimates imply an increment bound with a
power of the smaller scale. No estimate for an ordered, nonsymmetric
multilinear representative is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset Reference
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s d K k a J l b : ℕ} {q z : Letters A} {δ ε D E C : ℝ}

def multiplier (d : ℕ) (C : ℝ) :=
  secantCost (d+1)*(C*(1+((d+1:ℕ):ℝ))^(d+1))

theorem multiplier_nonneg (d : ℕ) (hC : 0 < C) : 0 ≤ multiplier d C :=
  mul_nonneg (secantCost_nonneg _) (by positivity)

theorem difference {P : Pair A s → Pair A s} (hp : Form (d+1) P)
    (hK : 0 < K) (hJ : 0 < J) (hC : 0 < C)
    (h : ∀ D > (0:ℝ), ∀ v, Bound q z J l b ε D v →
      Bound z q K k a δ (C*D^(d+1)) (P v))
    {u v : Pair A s} (hE : 0 < E) (hD : E ≤ D)
    (hv : Bound q z J l b ε D v) (he : Bound q z J l b ε E (u-v)) :
    Bound z q K k a δ (multiplier d C * D^d * E) (P u - P v) := by
  have hd := hE.trans_le hD
  let w := (D/E) • (u-v)
  have hw : Bound q z J l b ε D w := by
    simpa only [abs_of_pos (div_pos hd hE),div_mul_cancel₀ _ hE.ne'] using he.scale (D/E)
  let M := (1+((d+1:ℕ):ℝ))*D
  have hM : 0 < M := by unfold M; positivity
  have hb (i : ℕ) (hi : i ∈ range (d+1+1)) :
      Bound z q K k a δ (C*M^(d+1)) (P (v+(i:ℝ) • w)) := by
    refine h M hM _ ((hv.add (hw.scale i) hJ).mono le_rfl le_rfl le_rfl le_rfl ?_)
    unfold M
    rw [abs_of_nonneg (Nat.cast_nonneg _),add_mul,one_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hd.le)
  have ht := secant hK hp v w (div_pos hE hd) ((div_le_one hd).mpr hD)
    (by positivity) hb
  have h₁ : v+(E/D) • w = u := by
    unfold w
    rw [smul_smul,show E/D*(D/E) = 1 by field_simp,one_smul,add_sub_cancel]
  have h₂ : E/D*(secantCost (d+1)*(C*M^(d+1))) = multiplier d C * D^d * E := by
    unfold M multiplier
    rw [mul_pow,pow_succ D]
    field_simp
  rwa [h₁,h₂] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
