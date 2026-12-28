module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Square

/-! Uniform exponential control of polynomial expressions in a mesoscopic
depth. The constants are fixed before the observation radius grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Acceleration

/-- Exponential control on a logarithmic interval. -/
def ExpBound (f : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, ∀ᶠ L : ℝ in atTop, ∀ d ∈ Set.Icc 1 (Real.exp L), |f d| ≤ Real.exp (A * L)

namespace ExpBound

variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : ExpBound (fun _ => a) := by
  refine ⟨1, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop |a|] with L h d _
  rw [one_mul]
  exact h

theorem depth : ExpBound (fun d => d) := by
  refine ⟨1, ?_⟩
  filter_upwards with L d h
  rw [abs_of_nonneg (zero_le_one.trans h.1), one_mul]
  exact h.2

theorem mul (hf : ExpBound f) (hg : ExpBound g) : ExpBound (fun d => f d * g d) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with L ha hb d hd
  rw [abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul (ha d hd) (hb d hd) (abs_nonneg _) (Real.exp_pos _).le

theorem add (hf : ExpBound f) (hg : ExpBound g) : ExpBound (fun d => f d + g d) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨1 + max A B, ?_⟩
  filter_upwards [hA, hB, eventually_ge_atTop (1 : ℝ)] with L ha hb hL d hd
  have h₀ := zero_le_one.trans hL
  have h₂ : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have h₁ := (ha d hd).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left A B) h₀))
  have h₃ := (hb d hd).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right A B) h₀))
  rw [add_mul, one_mul, Real.exp_add]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le

theorem pow (hf : ExpBound f) (n : ℕ) : ExpBound (fun d => f d ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem absorb (hf : ExpBound f) :
    ∀ᶠ L : ℝ in atTop, ∀ d ∈ Set.Icc 1 (Real.exp L),
      f d * (1 + L) ^ 10 ≤ Real.exp (L ^ 2) := by
  obtain ⟨A, hA⟩ := hf
  filter_upwards [hA, eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (A + 10)]
    with L ha hL hB d hd
  have he : 1 + L ≤ Real.exp L := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul ((le_abs_self _).trans (ha d hd))
    (pow_le_pow_left₀ (by positivity) he 10) (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right hB hL]

open Posterior

variable (c B : ℝ)

theorem budget : ExpBound (fun d => B * d ^ 4) := (const _).mul (depth.pow 4)

theorem moment (m : ℕ) : ExpBound (fun d => momentCost (c / d ^ 4) (B * d ^ 4) m) := by
  have he (d : ℝ) : (B * d ^ 4 + 1) / (c / d ^ 4) = (B * d ^ 4 + 1) * d ^ 4 * c⁻¹ := by
    rw [div_div_eq_mul_div, div_eq_mul_inv]
  simp only [momentCost, he]
  exact (((const 1).add ((((budget B).add (const 1)).mul (depth.pow 4)).mul
    (const c⁻¹))).pow m).add ((const (m.factorial : ℝ)).mul (budget B))

theorem score (m : ℕ) : ExpBound (fun d => scoreCost (c / d ^ 4) (B * d ^ 4) m) := by
  have h := moment c B (2 * m)
  have h' := ((const ((2 : ℝ) ^ (2 * m))).mul ((const 1).add h)).add h
  exact (const ((2 : ℝ) ^ m)).mul (h'.add h')

theorem rate (m : ℕ) : ExpBound (fun d => rateCost (c / d ^ 4) (B * d ^ 4) m) := by
  have h := moment c B (2 * m)
  exact (const ((2 : ℝ) ^ m)).mul ((score c B m).add ((const ((2 : ℝ) ^ m)).mul ((h.add h).add (h.add h))))

theorem mixed : ExpBound (fun d => mixedCost (c / d ^ 4) (B * d ^ 4)) := by
  have ha := score c B 1
  have hb := (const 2).mul (score c B 2)
  have he := (const 3).mul (score c B 3)
  exact (hb.add (ha.pow 2)).add
    ((he.add (((const 3).mul hb).mul ha)).add ((const 2).mul (ha.pow 3)))

theorem cross : ExpBound (fun d => crossCost (c / d ^ 4) (B * d ^ 4)) :=
  ((rate c B 2).add (score c B 2)).add ((rate c B 1).mul (score c B 1))

theorem ordered : ExpBound (fun d => orderedCost (c / d ^ 4) (B * d ^ 4)) :=
  ((mixed c B).add (rate c B 1)).add ((const 2).mul (cross c B))

theorem scale : ExpBound (fun d => Cluster.scaleCost (c / d ^ 4) (B * d ^ 4)) :=
  (const ((5 : ℝ) ^ 6)).mul (((const 1).add (moment c B 12)).add (const Grid.noiseMoment))

theorem price : ExpBound (fun d => orderedPrice (c / d ^ 4) (B * d ^ 4)) :=
  ((ordered c B).pow 2).mul (scale c B)

end ExpBound

theorem eventually_orderedPrice (c B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ d ∈ Set.Icc 1 (Real.exp L),
      orderedPrice (c / d ^ 4) (B * d ^ 4) * (1 + L) ^ 10 ≤ Real.exp (L ^ 2) :=
  (ExpBound.price c B).absorb

end Acceleration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
