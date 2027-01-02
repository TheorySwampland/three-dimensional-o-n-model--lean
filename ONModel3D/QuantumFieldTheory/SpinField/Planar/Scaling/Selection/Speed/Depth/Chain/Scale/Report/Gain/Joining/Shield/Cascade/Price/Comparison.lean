module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Price.Evaluation
import Mathlib.Tactic.Linarith

/-! Separate the vanishing sampling error from the fixed price of a calibrated event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured

open Finset Real
open scoped Classical

variable {x v γ χ t u z ε θ K P p D : ℝ} {m n r : ℕ}

def Compared (x v γ χ u ε : ℝ) :=
  v ∈ Set.Icc (0:ℝ) 1 ∧ ∃ y, |x-y| ≤ ε ∧ |y-v| ≤ γ * exp u * v^χ

theorem Compared.single (h : Compared x v γ χ 1 θ)
    (hg : 0 ≤ γ) (hc : 0 ≤ χ) (hc' : χ ≤ 1)
    (hh : γ*exp 1 ≤ θ) (hx : x ≤ θ) :
    v ≤ 3*θ := by
  obtain ⟨hv,y,hy,he⟩ := h
  linarith only [hx,hh,(abs_le.mp hy).1,(fraction he hv hg hc hc').1]

theorem Compared.family (h : Compared x v γ χ u ε)
    (hg : 0 ≤ γ) (hc : 0 ≤ χ) (hc' : χ ≤ 1) :
    x ≤ ε + (1+γ*exp u) * v^χ := by
  obtain ⟨hv,y,hy,he⟩ := h
  linarith only [(abs_le.mp hy).2,(fraction he hv hg hc hc').2]

def allowance (θ : ℝ) := min 1 (θ/exp 1)

theorem allowance_pos (hθ : 0 < θ) : 0 < allowance θ :=
  lt_min zero_lt_one (div_pos hθ (exp_pos _))

theorem allowance_limit (θ : ℝ) : allowance θ * exp 1 ≤ θ :=
  (le_div_iff₀ (exp_pos 1)).mp (min_le_right _ _)

theorem names_bound (hu : 1 ≤ u) (hn : (n:ℝ) ≤ K*u) (r : ℕ) :
    (n:ℝ)+r+1 ≤ (K+r+1)*u := by
  linarith only [hu,hn,le_mul_of_one_le_right (Nat.cast_nonneg r) hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.Stationary.Measured
end
