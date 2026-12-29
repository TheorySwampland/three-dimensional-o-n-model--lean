module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tail
import Mathlib.Tactic.Ring

/-! The source table loses under one refinement exactly the average of two
charges with a short base. The uniform angular tail is therefore a bound
of these two charges at the scale of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter MeasureTheory Set
open Loop (patch)
open Loop.Ratio (radius)
open Physical (poleValue increment)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

section Step

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {η : ℝ × ℝ → ℝ} {n : ℕ}

/-- The latitude table exists on the mesh of index n. -/
structure Readable (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (η : ℝ × ℝ → ℝ) (n : ℕ) : Prop where
  finite : ∀ᵐ z : ℝ × ℝ, z ∈ patch → ∀ k, 0 < k → k + 2 ≤ 12*n →
    slot ξ (placed M (orbit z)) n k (radius z) ≠ ⊤
  integrable : Integrable fun z => η z * Quiet.field (poleValue ξ (placed M (orbit z)))
    (increment ξ (placed M (orbit z))) n (radius z)

/-- Two charges of the refined mesh, times the number of its arcs. -/
def stepCost (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (η : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ z, η z * (16 * n * (2 * increment ξ (placed M (orbit z)) (2*n) 1 (radius z) +
    increment ξ (placed M (orbit z)) (2*n) 2 (radius z)))

theorem stepCost_nonneg (hη : 0 ≤ η) : 0 ≤ stepCost ξ M η n :=
  integral_nonneg fun z => mul_nonneg (hη z) (mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))

theorem sourceTable_step (v : Vacuum ξ) (hM : Seamless M) (hr : Round ξ M)
    (hη : tsupport η ⊆ patch) (hn : 0 < n) (h₁ : Readable ξ M η n) (h₂ : Readable ξ M η (2*n)) :
    sourceTable ξ M η n - sourceTable ξ M η (2*n) = stepCost ξ M η n := by
  rw [sourceTable, sourceTable, ← integral_sub h₁.integrable h₂.integrable, stepCost]
  refine integral_congr_ae ?_
  filter_upwards [h₂.finite] with z hf
  by_cases hz : z ∈ patch
  · rw [← mul_sub, field_step v (hM.placed (orbit_pos hz)) (hr.placed (orbit_pos hz))
      (ratio_mem hz) hn (hf hz)]
  · have h0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hη h)
    simp only [h0, zero_mul, sub_zero]

end Step

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {η : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {Δ : ℝ} {s : ℝ → ℤ} {g : ℤ → ℝ}
    {j₀ : ℕ}

/-- It suffices to bound the two charges by a summable function of the
ratio of the mesh to the length of the source, and to let them vanish at
each fixed ratio. -/
theorem tail_of_cost (hM : Seamless (planeNet G.net)) (hη : tsupport η ⊆ patch) (hp : 0 ≤ η)
    (hv : ∀ᶠ T in atTop, Vacuum (ξ T) ∧ Round (ξ T) (planeNet G.net) ∧
      ∀ j ≥ j₀, Readable (ξ T) (planeNet G.net) η (2^j))
    (hg : Summable g)
    (hb : ∀ᶠ T in atTop, ∀ j ≥ j₀, stepCost (ξ T) (planeNet G.net) η (2^j) ≤ g (j - s T))
    (h0 : ∀ k : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ j ≥ j₀, (j:ℤ) - s T = k →
      stepCost (ξ T) (planeNet G.net) η (2^j) ≤ ε) : Tail η G ξ F Δ := by
  have he : ∀ᶠ T in atTop, ∀ j ≥ j₀,
      |sourceTable (ξ T) (planeNet G.net) η (2^j) -
        sourceTable (ξ T) (planeNet G.net) η (2^(j+1))| =
      stepCost (ξ T) (planeNet G.net) η (2^j) := by
    filter_upwards [hv] with T hT j hj
    have h' := hT.2.2 (j+1) (hj.trans (Nat.le_succ j))
    rw [pow_succ'] at h' ⊢
    rw [sourceTable_step hT.1 hM hT.2.1 hη (pow_pos two_pos j) (hT.2.2 j hj) h',
      abs_of_nonneg (stepCost_nonneg hp)]
  refine tail_of_dominated (V := fun T => sourceTable (ξ T) (planeNet G.net) η) (s := s)
    (j₀ := j₀) hg ?_ fun k ε hε => ?_
  · filter_upwards [he,hb] with T h₁ h₂ j hj
    exact (h₁ j hj).trans_le (h₂ j hj)
  · filter_upwards [he,h0 k ε hε] with T h₁ h₂ j hj hk
    exact (h₁ j hj).trans_le (h₂ j hj hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
