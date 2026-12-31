module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Track the dependence of the estimates on two variable
local bounds while all wall constants remain fixed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

def CostGrowth (n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ R ≥ (1:ℝ), ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → |f x y| ≤ C*R^n

namespace CostGrowth

variable {n m : ℕ} {f g : ℝ → ℝ → ℝ}

theorem constant (n : ℕ) (a : ℝ) : CostGrowth n (fun _ _ => a) := by
  refine ⟨|a|+1,by positivity,fun R hr _ _ _ _ => ?_⟩
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))

theorem first : CostGrowth 1 (fun x _ => x) :=
  ⟨1,one_pos,fun _ _ _ _ hx _ => by simpa using hx⟩

theorem second : CostGrowth 1 (fun _ y => y) :=
  ⟨1,one_pos,fun _ _ _ _ _ hy => by simpa using hy⟩

theorem add (hf : CostGrowth n f) (hg : CostGrowth n g) :
    CostGrowth n (fun x y => f x y + g x y) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  exact ⟨C+D,add_pos hC hD,fun R hr x y hx hy =>
    (abs_add_le _ _).trans ((add_le_add (h R hr x y hx hy) (k R hr x y hx hy)).trans_eq
      (add_mul ..).symm)⟩

theorem mul (hf : CostGrowth n f) (hg : CostGrowth m g) :
    CostGrowth (n+m) (fun x y => f x y * g x y) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C*D,mul_pos hC hD,fun R hr x y hx hy => ?_⟩
  rw [abs_mul,pow_add]
  have hh := h R hr x y hx hy
  exact (mul_le_mul hh (k R hr x y hx hy) (abs_nonneg _)
    ((abs_nonneg _).trans hh)).trans_eq (by ring)

theorem left (hf : CostGrowth n f) (a : ℝ) :
    CostGrowth n (fun x y => a * f x y) := by
  simpa only [zero_add] using (constant 0 a).mul hf

theorem right (hf : CostGrowth n f) (a : ℝ) :
    CostGrowth n (fun x y => f x y * a) :=
  hf.mul (constant 0 a)

theorem positive (hf : CostGrowth n f) : CostGrowth n (fun x y => max (f x y) 0) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun R hr x y hx hy => ?_⟩
  rw [abs_of_nonneg (le_max_right ..)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (h R hr x y hx hy)

end CostGrowth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
