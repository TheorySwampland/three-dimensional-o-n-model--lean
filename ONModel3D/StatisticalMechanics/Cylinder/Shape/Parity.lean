module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Matsubara
import Mathlib.Tactic

/-! The phase picked up between opposite time slices is the parity of the frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real
variable {r : ℕ} {s u : ℝ}

theorem alternating {f : ℤ → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum (fun j : ℤ => f (2*j)) b) :
    HasSum (fun j : ℤ => (-1:ℝ)^j * f j) (2*b - a) := by
  let ι : ℤ → ℤ := fun j => 2*j
  have hi : Function.Injective ι := mul_right_injective₀ (by decide : (2:ℤ) ≠ 0)
  have hu : HasSum ((Set.range ι).indicator f) b :=
    hasSum_subtype_iff_indicator.mp ((hi.hasSum_range_iff (f := f)).mpr hg)
  refine ((hu.mul_left 2).sub hf).congr_fun fun j => ?_
  have hh : j ∈ Set.range ι ↔ Even j := by
    rw [even_iff_two_dvd]
    exact ⟨fun ⟨k,hk⟩ => ⟨k,hk.symm⟩,fun ⟨k,hk⟩ => ⟨k,hk.symm⟩⟩
  by_cases he : Even j
  · rw [Set.indicator_of_mem (hh.mpr he), he.neg_one_zpow]
    ring
  rw [Set.indicator_of_notMem (mt hh.mp he), (Int.not_even_iff_odd.mp he).neg_one_zpow]
  ring

theorem pole_even (s u : ℝ) (j : ℤ) : pole s u (2*j) = pole (s/2) u j := by
  unfold pole
  push_cast
  rw [div_div_eq_mul_div]
  ring

theorem response_half (hs : 0 < s) (hu : 0 < u) :
    2 * (s/2 / (2*√u) + response (s/2) u) - (s / (2*√u) + response s u) =
      s * Real.exp (-s * √u / 2) / (√u * (1 - Real.exp (-s * √u))) := by
  have hx : Real.exp (-s * √u / 2) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    rw [neg_mul, neg_div]
    exact neg_neg_of_pos (by positivity)
  have hy : Real.exp (-s * √u) < 1 := Real.exp_lt_one_iff.mpr
    (by rw [neg_mul]; exact neg_neg_of_pos (by positivity))
  have he : Real.exp (-s * √u) = Real.exp (-s * √u / 2)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [response, response, show -(s/2)*√u = -s * √u / 2 by ring, he]
  rw [he] at hy
  generalize Real.exp (-s * √u / 2) = x at hx hy ⊢
  have hx' := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  field_simp
  ring

theorem matsubara_half (hs : 0 < s) (hu : 0 < u) :
    HasSum (fun j : ℤ => (-1:ℝ)^j * pole s u j)
      (s * Real.exp (-s * √u / 2) / (√u * (1 - Real.exp (-s * √u)))) := by
  rw [← response_half hs hu]
  exact alternating (matsubara_real hs hu)
    ((matsubara_real (half_pos hs) hu).congr_fun (pole_even s u))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
