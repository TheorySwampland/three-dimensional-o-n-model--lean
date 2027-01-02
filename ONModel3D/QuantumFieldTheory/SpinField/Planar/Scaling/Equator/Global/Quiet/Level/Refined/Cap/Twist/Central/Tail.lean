module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the differences from the first preparation to the limiting weighted vacuum response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

variable {X : ℕ → H →L[ℂ] H}

theorem tail (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hf : Fast.Test M Ω F P m) (hp : 0 ≤ P) (hA : 1 ≤ A) (hk : 1 ≤ k)
    (hm : 2*(m:ℝ) ≤ k) (h : ∀ n : ℕ, Trial M Ω z A (k+n) (X n))
    (ht : Tendsto (fun n => Echo.value F Ω (X n Ω)) atTop (𝓝 (Echo.value F Ω z))) :
    ‖2 * Echo.value F Ω z - 2 * Echo.value F Ω (X 0 Ω)‖ ≤ 24 * size A P m k * exp (-k) := by
  let a n := 2 * Echo.value F Ω (X n Ω)
  let w := Refined.Transfer.weight m
  let C := coefficient A P m
  have hc : 0 ≤ C := coefficient_nonneg hA hp m
  have hh (n : ℕ) : ‖a n - a 0‖ + 24*C*w (k+n) ≤ 24*C*w k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 1 ≤ k+n := hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have he := h (n+1)
      rw [Nat.cast_add,Nat.cast_one,← add_assoc k] at he ⊢
      have hd : ‖a n-a (n+1)‖ ≤ 6*C*w (k+n) := step u v hΩ hf hp hA hn (h n) he
      have hw : 4*w (k+n+1) ≤ 3*w (k+n) := Refined.Transfer.weight_step hn
        (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      rw [norm_sub_rev] at hd
      linarith only [ih,hd,mul_le_mul_of_nonneg_left hw hc,
        norm_sub_le_norm_sub_add_norm_sub (a (n+1)) (a n) (a 0)]
  have hl : Tendsto a atTop (𝓝 (2 * Echo.value F Ω z)) := ht.const_mul _
  apply le_of_tendsto ((hl.sub_const (a 0)).norm)
  filter_upwards with n
  have hw : 0 < w (k+n) := Refined.Transfer.weight_pos m
    (hk.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  refine (le_add_of_nonneg_right (by positivity : 0 ≤ 24*C*w (k+n))).trans
    ((hh n).trans_eq ?_)
  unfold C w size Refined.Transfer.weight
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
