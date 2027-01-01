module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Iteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Collect the polynomial losses from one degree advance. A single common
exponential factor bounds the propagated and the newly generated error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

def factor (N d : ℕ) (B : ℝ) := 3*(1+N)^2*(1+d)*B^2

theorem factor_one (N d : ℕ) (hB : 1 ≤ B) : 1 ≤ factor N d B := by
  have hn : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hd : 1 ≤ 1+(d:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 3) (one_le_pow₀ hn)) hd)
    (one_le_pow₀ hB)

variable {t d : ℕ} {u : ℕ → Letters A} {hn : n ≤ N} {F : ℕ → Test A N}

theorem advance (hH : 0 ≤ H) (hB : 1 ≤ B) (hE : 0 ≤ E)
    (h₀ : Approx (u 0) hn R r H 0 (F 0))
    (hstep : ∀ i < t, ∀ X Y, Approx (u i) hn R r X Y (F i) →
      Approx (u (i+1)) hn R r (X+d*(B*H)) (Y+(B*E)*X+d*(B*(E*H)+(B*E)*H)) (F (i+1)))
    (ht : t ≤ N) :
    Approx (u t) hn R r (factor N d B * H) (E * (factor N d B * H)) (F t) := by
  let L := (1+(N:ℝ))*(1+d)*B*H
  have hb := zero_lt_one.trans_le hB
  have hl : 0 ≤ L := by unfold L; positivity
  have ha : H + N * (d * (B * H)) ≤ L := by
    unfold L
    linarith only [le_mul_of_one_le_left hH hB,
      show 0 ≤ (N:ℝ)*B*H by positivity,show 0 ≤ (d:ℝ)*B*H by positivity]
  have he : (d:ℝ) * H ≤ L := by
    unfold L
    linarith only [le_mul_of_one_le_left (show 0 ≤ (d:ℝ)*H by positivity) hB,
      show 0 ≤ (N:ℝ)*B*H by positivity,show 0 ≤ (N:ℝ)*d*B*H by positivity,
      show 0 ≤ B*H by positivity]
  have hw : factor N d B * H = 3*(1+N)*B*L := by unfold factor L; ring
  have ha' := iterate hH (by positivity) (by positivity) (by positivity) ha h₀ hstep ht
  rw [hw]
  refine ha'.mono le_rfl le_rfl (le_mul_of_one_le_left hl ?_) ?_
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num : (1:ℝ) ≤ 3) (le_add_of_nonneg_right (Nat.cast_nonneg _))) hB
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (N:ℝ)*B*E by positivity),
    show 0 ≤ E*B*L by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
