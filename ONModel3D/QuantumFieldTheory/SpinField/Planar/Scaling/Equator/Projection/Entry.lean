module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Maximum
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# From individual scalar strip entries to uniform bounds

No linearity in the window is required. Finite real sums still have
real top values, and the lower-edge estimate controls all such sums
in the one-leg norm. This also descends through any vacuum null space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar

open UniqueCFT.Modular ClosedSubmodule Complex
open scoped Real InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : ℝ → H} {x y : H} {F G : ℂ → ℂ}

structure Entry (v : ℝ → H) (x : H) (F : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ F Borchers.interior
  cont : ContinuousOn F Borchers.strip
  bound : ∃ A : ℝ, ∀ z ∈ Borchers.strip, ‖F z‖ ≤ A
  lower : ∀ t : ℝ, F t = ⟪x, v t⟫_ℂ
  upper : ∀ t : ℝ, (F (t + π * I)).im = 0

namespace Entry

theorem zero (v : ℝ → H) : Entry v 0 (fun _ => 0) :=
  ⟨(differentiable_const _).differentiableOn, continuousOn_const, ⟨0, by simp⟩,
    fun _ => (inner_zero_left _).symm, fun _ => rfl⟩

theorem add (hf : Entry v x F) (hg : Entry v y G) : Entry v (x+y) (fun z => F z + G z) := by
  obtain ⟨A, ha⟩ := hf.bound
  obtain ⟨B, hb⟩ := hg.bound
  exact ⟨hf.hol.add hg.hol, hf.cont.add hg.cont,
    ⟨A+B, fun z hz => (norm_add_le _ _).trans (add_le_add (ha _ hz) (hb _ hz))⟩,
    fun t => by rw [hf.lower, hg.lower, inner_add_left],
    fun t => by rw [add_im, hf.upper, hg.upper, add_zero]⟩

theorem smul (hf : Entry v x F) (a : ℝ) : Entry v (a • x) (fun z => a • F z) := by
  obtain ⟨A, ha⟩ := hf.bound
  refine ⟨?_, ?_, ⟨‖a‖ * A, ?_⟩, ?_, ?_⟩
  · simp only [Complex.real_smul]
    exact (differentiable_const _).differentiableOn.mul hf.hol
  · simp only [Complex.real_smul]
    exact continuousOn_const.mul hf.cont
  · intro z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ha z hz) (norm_nonneg _)
  · intro t
    rw [hf.lower, Complex.real_smul, ← Complex.coe_smul, inner_smul_left, conj_ofReal]
  · intro t
    rw [Complex.real_smul, mul_im, ofReal_im, hf.upper, mul_zero, zero_mul, add_zero]

theorem estimate (hf : Entry v x F) {C : ℝ} (hc : ∀ t, ‖v t‖ ≤ C) {z : ℂ}
    (hz : z ∈ Borchers.strip) : ‖F z‖ ≤ C * ‖x‖ := by
  refine maximum hf.hol hf.cont hf.bound hf.upper ?_ hz
  intro t
  rw [hf.lower, mul_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hc t) (norm_nonneg _))

variable {ι : Type*} {K : Submodule ℝ H} {b : ι → K} {A : ι → ℂ → ℂ}

theorem finite (h : ∀ i, Entry v (b i).val (A i)) (w : ι →₀ ℝ) :
    Entry v (Finsupp.linearCombination ℝ b w).val
      (fun z => Finsupp.linearCombination ℝ (fun i => A i z) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact zero v
  | add u w hu hw => simp only [map_add]; exact hu.add hw
  | single i a => simp only [Finsupp.linearCombination_single]; exact (h i).smul a

end Entry
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Scalar
end
