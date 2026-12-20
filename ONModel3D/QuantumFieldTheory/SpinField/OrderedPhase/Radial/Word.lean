module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Graph
import Mathlib.Tactic.Ring

/-! Radius factors and the three-site angular reading in
continuity/small.md, lines 87–96. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Critical.AxialComparison
open scoped unitInterval

variable {V : Type}

theorem triple_sample (P Q : Sector) (u : V → I) (a : V → P.Ω) (b : V → Q.Ω)
    (i j k : V) :
    2 * left i j (sample P Q u a b) * left j k (sample P Q u a b) -
      left j j (sample P Q u a b) * left i k (sample P Q u a b) =
      ((u j).val * (radius u i * radius u k)) * triple P.dir i j k a := by
  have hr : radius u j ^ 2 = (u j).val := Real.sq_sqrt (u j).property.1
  rw [left_diagonal, left_sample, left_sample, left_sample, triple, ← hr]
  ring

theorem radius_pair_mem (i j : V) (u : V → I) :
    radius u i * radius u j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (radius_nonneg u i) (radius_nonneg u j),
    (mul_le_of_le_one_right (radius_nonneg u i) (Real.sqrt_le_one.mpr (u j).property.2)).trans
      (Real.sqrt_le_one.mpr (u i).property.2)⟩

theorem monotone_radius_pair (i j : V) :
    Monotone (fun u : V → I => radius u i * radius u j) :=
  fun u v huv => mul_le_mul (radius_mono huv i) (radius_mono huv j)
    (radius_nonneg u j) (radius_nonneg v i)

variable {a : (V → I) → ℝ}

theorem monotone_word (i j : V) (ha : Monotone a) (hb : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun u => (radius u i * radius u j) * a u) :=
  fun u v huv => mul_le_mul (monotone_radius_pair i j huv) (ha huv)
    (hb u).1 (radius_pair_mem i j v).1

theorem word_mem (i j : V) (hb : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1) (u : V → I) :
    (radius u i * radius u j) * a u ∈ Set.Icc (0 : ℝ) 1 := by
  have hr := radius_pair_mem i j u
  exact ⟨mul_nonneg hr.1 (hb u).1, (mul_le_of_le_one_right hr.1 (hb u).2).trans hr.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
