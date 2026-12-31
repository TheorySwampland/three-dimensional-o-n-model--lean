module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With width proportional to the eighth power, the logarithmic loss
costs at most one power relative to the inverse square estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : H} {a l δ B : ℝ}

def limit (l δ : ℝ) := min l (min (1/10^36) (δ/(12*10^60)))

theorem limit_pos (hl : 0 < l) (hd : 0 < δ) : 0 < limit l δ := by
  unfold limit
  positivity

theorem short (ha : a ∈ Ioc 0 (limit l δ)) :
    a/10^30 ∈ Ioc (0:ℝ) l ∧ a^8 ≤ a/10^30/1000000 ∧ a^8 ≤ 1 ∧
    12*a^8 ≤ δ*(a/10^30)^2 := by
  have hp := ha.1
  obtain ⟨hl,h⟩ := le_min_iff.mp ha.2
  obtain ⟨he,hd⟩ := le_min_iff.mp h
  have ht : a ≤ 1 := by linarith only [he]
  have h₁ : a^7 ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le ht (by decide : 1 ≤ 7)
  have h₂ : a^6 ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one hp.le ht (by decide : 1 ≤ 6)
  exact ⟨⟨by positivity,by linarith only [hp,hl]⟩,
    by linarith only [mul_le_mul_of_nonneg_left (h₁.trans he) hp.le],
    pow_le_one₀ hp.le ht,by linarith only
      [mul_le_mul_of_nonneg_left (h₂.trans hd) (sq_nonneg a)]⟩

theorem width_cost (ha : 0 < a) :
    12*a^8/(a/10^30)^2 * log (a/10^30/(12*a^8)) ≤ 84*10^60*a^5 := by
  have hd : a/10^30/(12*a^8) ≤ (1/a)^7 := by
    field_simp
    norm_num
  have ht : log (a/10^30/(12*a^8)) ≤ 7*(1/a) := by
    apply (log_le_log (by positivity) hd).trans
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (show 0 < 1/a by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ 12*a^8/(a/10^30)^2)).trans (le_of_eq ?_)
  field_simp
  ring

theorem average (hp : Priced x M l δ B) (hb : 0 < B) (ha : a ∈ Ioc 0 (limit l δ)) :
    Average (Paid x M (a/10^30) (12*a^8)) (B*(84*10^60*a^5)) :=
  (hp _ (short ha).1 _ (mul_pos (by norm_num) (pow_pos ha.1 8))
    (short ha).2.2.2).mono (mul_le_mul_of_nonneg_left (width_cost ha.1) hb.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
