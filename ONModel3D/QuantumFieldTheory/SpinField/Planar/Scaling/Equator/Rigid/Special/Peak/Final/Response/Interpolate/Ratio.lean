module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Interpolate.Denominator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrarily high derivatives at the base of a controlled real arc
with a normalized denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Difference

variable {A B C D K p r ε t : ℝ} {f g : ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ}

open Interpolate (Controlled)

theorem quotient (n : ℕ) (hp : 0 < p) (hK : 0 ≤ K) :
    ∃ H ≥ (1:ℝ), ∀ {C : ℝ} {f g : ℝ → ℝ} {a : ℕ → ℝ}, 0 ≤ C →
      Series K g → g 0 = 1 → Controlled C p (fun x => f x * g x) →
      Order n f a → |a n| ≤ H*C := by
  induction n generalizing p with
  | zero =>
    refine ⟨2,one_le_two,?_⟩
    intro C f g a hC hg h₀ hf ha
    simpa only [h₀,mul_one,ha.1] using origin hf
  | succ n ih =>
    obtain ⟨U,hU,hu⟩ := ih (p := 2*p) (by positivity)
    obtain ⟨T,hT,ht⟩ := remove hp hK
    refine ⟨U*T*2^n,one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hU hT) (one_le_pow₀ (by norm_num)),?_⟩
    intro C f g a hC hg h₀ hf ha
    have hw := ha.next
    have hv : Tendsto (shift f (a 1)) (𝓝[>] 0) (𝓝 (a 1)) := by
      simpa only [shift,ite_true] using hw.limit
    have hh := hu (mul_nonneg (zero_le_one.trans hT) hC) hg.narrow
      (by simpa only [zero_div]) (ht hC hg h₀ hf hv) hw
    rw [tail,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n),div_le_iff₀ (by positivity)] at hh
    exact hh.trans_eq (by ring)

theorem ratio (n : ℕ) (hp : 0 < p) (hK : 0 ≤ K) :
    ∃ H ≥ (1:ℝ), ∀ {C : ℝ} {f g : ℝ → ℝ}, 0 ≤ C → Series K g → g 0 = 1 →
      Controlled C p (fun x => f x * g x) → ContDiff ℝ n f →
      |iteratedDeriv n f 0| ≤ H*C := by
  obtain ⟨H,hH,h⟩ := quotient n hp hK
  have hn : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  refine ⟨H*n.factorial,one_le_mul_of_one_le_of_one_le hH hn,?_⟩
  intro C f g hC hg h₀ hf ha
  have ht := h hC hg h₀ hf (taylor ha)
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le hn),div_le_iff₀ (zero_lt_one.trans_le hn)] at ht
  exact ht.trans_eq (by ring)

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
