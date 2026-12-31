module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field.Estimate

/-! Vanishing for powers of magnetic readings with arbitrary complex
weights. The same selected temperature works for all such arrays,
including weights chosen after the temperature. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field

open Filter PhaseDiagram Synchronous Window QuantumFieldTheory.SpinField
open scoped Topology

variable {d : ℕ} {β b D C ρ : ℝ} {p : XY.Charge Site} [NonGaussian.IsBoundaryPhase β]

theorem power (h : Regular family b β) (hb : 0 ≤ b)
    (hp : ∀ z : Circle, p (fun _ => z) = 1) {z : ℕ → ℝ}
    (hz : ∀ᶠ n : ℕ in atTop, z n ^ 2 * (boxSum (XY.freeState β) (2^n) / ((2:ℝ)^n)^3) ≤ C)
    {w : ∀ n : ℕ, Weight d (2^n)} (hw : ∀ n i, ‖w n i‖ ≤ D) (hD : 0 ≤ D)
    (m : ℕ) (hρ : ρ < 3) :
    Tendsto (fun n : ℕ => ((2:ℝ)^n)^ρ *
      mark β p (((z n / ((2:ℝ)^n)^3)^m) • realPower (w n) m)) atTop (𝓝 0) := by
  have hβ := (NonGaussian.Threshold.beta_pos (β := β)).le
  let F (j n : ℕ) := ((2:ℝ)^n)^ρ * ((z n / ((2:ℝ)^n)^3)^m *
    (((m.choose j : ℝ) / 2^m) * mark β p (word (w n) j (m-j))))
  have ht (j : ℕ) (hj : j ∈ Finset.range (m+1)) : Tendsto (F j) atTop (𝓝 0) := by
    by_cases he : j = m - j
    · have hm : m = j + j := by have := Finset.mem_range.mp hj; omega
      have hu := (diagonal h hb hp hz hw hD j hρ).const_mul ((m.choose j : ℝ) / 2^m)
      rw [mul_zero] at hu
      refine hu.congr fun n => ?_
      unfold F
      rw [← he, ← hm]
      ring
    · have hz' : F j = fun _ => 0 := by
        funext n
        simp only [F, unbalanced hβ hp (w n) he, mul_zero]
      rw [hz']
      exact tendsto_const_nhds
  have hv := tendsto_finsetSum _ ht
  rw [Finset.sum_const_zero] at hv
  refine hv.congr fun n => ?_
  simp only [F, realPower, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Field
