module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Evaluate a tempered coefficient about a moving time, with one
extra small power to pay for its tilt on each fixed interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Asymptotics Reference
open Meet (PositiveScale window)
open Meet.Green (discount discount_pos)
open Jet (Panel Tame)
open scoped Classical

def slot (R j : ℕ → ℕ) (s : ℕ × ℤ) := ((R (j s.1):ℤ)+s.2).toNat

structure Inside (R j : ℕ → ℕ) (s : ℕ × ℤ) : Prop where
  eq : (slot R j s:ℤ) - R (j s.1) = s.2
  step : slot R j (after s) = slot R j s + 1
  upper : slot R j s < 2 * R (j s.1)
  lower : R (j s.1) ≤ 2 * slot R j s

variable {l g : Filter ℕ} {y : ℕ → ℝ} {R S j : ℕ → ℕ}
    {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {p q : ℕ → ℕ → Letters A}
    {V : Panel A X S} {x : ℕ → X}

theorem inside (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ)) (B : ℝ) :
    ∀ᶠ s in slice l y B, Inside R j s := by
  filter_upwards [room hy hr B] with s hs
  constructor <;> simp only [slot,after] <;> omega

theorem pull (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (R (j s):ℝ)) (hj : Tendsto j l g)
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1) (h : Tame g R p q V)
    (n m : ℕ) (hn : m < n) :
    ∃ k ≥ 2, ∀ B > (0:ℝ),
      Budget (slice l y B) (fun s => y s.1)
        (fun s => p (j s.1) (slot R j s)) (fun s => q (j s.1) (slot R j s))
        (S := fun s => S (j s.1))
        (fun s => y s.1^n • V (j s.1) (x s.1) (slot R j s)) m k := by
  obtain ⟨k,a,hk,h⟩ := h
  refine ⟨k,hk,fun B hB => ⟨a,fun K hK => ?_⟩⟩
  obtain ⟨d,hd,h⟩ := h K hK
  have hγ := div_pos (by norm_num : (0:ℝ) < 1/4) hB
  obtain ⟨C,hC,h⟩ := h _ hγ
  have hm : (m:ℝ) < n-1/4 := by
    have : (m:ℝ)+1 ≤ n := by exact_mod_cast hn
    linarith only [this]
  have hu := discounted hy hγ (div_mul_cancel₀ _ hB.ne').le hm hC.le
  refine ⟨d,hd,?_⟩
  filter_upwards [hu,inside hy hr B,(time_limit l y B).eventually
    ((hj.eventually h).and (hx.and hy.pos))] with s hu hi hs
  have hv := (hs.1 _ hs.2.1 _ hi.upper).scale (y s.1^n)
  rw [abs_of_pos (pow_pos hs.2.2 _),hi.eq] at hv
  rw [Real.rpow_natCast,Real.rpow_natCast] at hu
  exact hv.mono le_rfl le_rfl le_rfl le_rfl hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
