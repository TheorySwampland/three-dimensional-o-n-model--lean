module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Bootstrap.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Passing from a finite arm history to a discounted future

The weighted supremum of the arms is formed only after the price of
the entire finite history has been estimated. In particular no a priori
growth at infinity is imposed on the physical arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M K δ r : ℝ} {f g : ℝ → ℝ}

theorem FiniteWeight.shift (h : FiniteWeight f) (hr : 0 < r) (n : ℕ) :
    (4/5:ℝ)^n * future f (r * 2^n) ≤ future f r := by
  rw [← le_div_iff₀' (by positivity : 0 < (4/5:ℝ)^n)]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨m,rfl⟩
  rw [le_div_iff₀' (by positivity),← mul_assoc,← pow_add,mul_assoc r,← pow_add]
  exact h.entry hr _

theorem FiniteWeight.envelope (h : FiniteWeight f) : FiniteWeight (future f) :=
  fun r hr => ⟨future f r,by rintro _ ⟨n,rfl⟩; exact h.shift hr n⟩

theorem FiniteWeight.idem (h : FiniteWeight f) (hr : 0 < r) :
    future (future f) r = future f r := by
  refine le_antisymm (csSup_le (range_nonempty _) ?_) (h.envelope.le hr)
  rintro _ ⟨n,rfl⟩
  exact h.shift hr n

theorem FiniteWeight.dominated (h : FiniteWeight f) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hg : ∀ r > (0:ℝ), g r ≤ K + δ * future f r) (hr : 0 < r) (n : ℕ) :
    (4/5:ℝ)^n * g (r*2^n) ≤ K + δ * future f r := by
  have hw : 0 ≤ (4/5:ℝ)^n := by positivity
  refine (mul_le_mul_of_nonneg_left (hg _ (by positivity)) hw).trans ?_
  rw [mul_add,mul_left_comm ((4/5:ℝ)^n) δ]
  exact add_le_add (mul_le_of_le_one_left hK
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)))
    (mul_le_mul_of_nonneg_left (h.shift hr n) hδ)

theorem Absorbed.finite (h : Absorbed S (future f)) (hf : FiniteWeight f)
    (hm : MonotoneOn f (Ioi 0)) : FiniteWeight (peak S) := by
  obtain ⟨K,hK,hb⟩ := h.control (hf.mono hm) one_pos
  intro r hr
  refine ⟨K+1*future f r,?_⟩
  rintro _ ⟨n,rfl⟩
  exact hf.dominated hK zero_le_one hb hr n

theorem Absorbed.weighted (h : Absorbed S (future f)) (hf : FiniteWeight f)
    (hm : MonotoneOn f (Ioi 0)) :
    ∀ δ > (0:ℝ), ∃ K ≥ (0:ℝ), ∀ r > (0:ℝ),
      future (peak S) r ≤ K + δ * future f r := by
  intro δ hδ
  obtain ⟨K,hK,hb⟩ := h.control (hf.mono hm) hδ
  refine ⟨K,hK,fun r hr => csSup_le (range_nonempty _) ?_⟩
  rintro _ ⟨n,rfl⟩
  exact hf.dominated hK hδ.le hb hr n

theorem uniform (hK : 0 ≤ K) (hg : ∀ r > (0:ℝ), f r ≤ K*(1+log (2+r)))
    (h : ∃ D ≥ (0:ℝ), ∃ N : ℕ, ∀ r > (0:ℝ), f r ≤ D + (1/4) * future f (r*2^N)) :
    ∃ A ≥ (0:ℝ), ∀ r > (0:ℝ), f r ≤ A := by
  obtain ⟨D,hD,N,hh⟩ := h
  exact ⟨2*D,by positivity,fun _ hr => delayed hK hg hD (N := N) hh hr⟩

theorem future_le (hK : 0 ≤ K) (hg : ∀ r > (0:ℝ), f r ≤ K) (hr : 0 < r) :
    future f r ≤ K := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨n,rfl⟩
  exact (mul_le_mul_of_nonneg_left (hg _ (by positivity)) (by positivity :
    0 ≤ (4/5:ℝ)^n)).trans (mul_le_of_le_one_left hK
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse.Bootstrap
end
