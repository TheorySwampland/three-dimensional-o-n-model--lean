module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! First choose the mesh width, then choose the noise level after the
finite covering is fixed, ising-ii/random.md, lines 86–91. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

private theorem exists_small {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0 : ℝ), P x) :
    ∃ x, 0 < x ∧ x < 1 ∧ P x := by
  have h₀ : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have h₁ : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 := gt_mem_nhds zero_lt_one
  exact (h₀.and ((h₁.and h).filter_mono nhdsWithin_le_nhds)).exists

theorem choose_width {b β : ℝ} (hb : 5*b < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 5 * (b + 12 * β * Real.sqrt δ) < 1 := by
  have hc : Continuous (fun δ => 5 * (b + 12 * β * Real.sqrt δ)) := by fun_prop
  obtain ⟨δ, hd, h1, he⟩ := exists_small ((hc.tendsto 0).eventually_lt_const
    (by simpa using hb : 5 * (b + 12 * β * Real.sqrt 0) < 1))
  exact ⟨δ, hd, h1.le, he⟩

theorem choose_noise {b m q : ℝ} (hb : 5*b < 1) (hm : 0 < m) (hq : 0 < q) (β : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      let α := Real.exp (12*β) * ε / (m * (1-ε) * q)
      α < 1 ∧ 5 * (b + 3 * Real.sqrt α + Real.sqrt (2*ε)) < 1 := by
  let A (ε : ℝ) := Real.exp (12*β) * ε / (m * (1-ε) * q)
  have ha : ContinuousAt A 0 := by
    unfold A
    fun_prop (disch := simp [hm.ne', hq.ne'])
  have h0 : A 0 = 0 := by simp [A]
  have hc : ContinuousAt (fun ε => 5 * (b + 3 * Real.sqrt (A ε) + Real.sqrt (2*ε))) 0 := by
    fun_prop
  refine exists_small ((ha.eventually_lt_const (by simp [h0] : A 0 < 1)).and ?_)
  exact hc.eventually_lt_const (by simpa only [h0, Real.sqrt_zero, mul_zero, add_zero] using hb :
    5 * (b + 3 * Real.sqrt (A 0) + Real.sqrt (2*0)) < 1)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
