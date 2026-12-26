module

public import Mathlib.Analysis.Convex.Approximation
public import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith

/-! A finite collection of affine minorants for the displacement cost on a compact set.
Two auxiliary lines of distinct slopes ensure strict convexity after smoothing,
including when the given cost is itself affine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation

open Set
open scoped Topology

variable {c : ℝ → ℝ} {K : Set ℝ} {ε : ℝ}

theorem continuous_of_convex (hc : ConvexOn ℝ univ c) : Continuous c :=
  continuousOn_univ.mp (hc.continuousOn isOpen_univ)

private theorem finite_support (hc : ConvexOn ℝ univ c) (hK : IsCompact K) (he : 0 < ε) :
    ∃ (s : Finset ℝ) (a b : ℝ → ℝ), (∀ i x, a i * x + b i ≤ c x) ∧
      ∀ x ∈ K, ∃ i ∈ s, c x - ε ≤ a i * x + b i := by
  have hcont := continuous_of_convex hc
  have hs (x : ℝ) := hc.exists_affine_le_of_lt_real (mem_univ x)
    (sub_lt_self (c x) (half_pos he)) isClosed_univ hcont.continuousOn.lowerSemicontinuousOn
  choose a b hle heq using hs
  let U (y : ℝ) := {x | c x - ε < a y * x + b y}
  have hu (y : ℝ) : U y ∈ 𝓝 y := by
    have ho : IsOpen (U y) := isOpen_lt (hcont.sub continuous_const)
      ((continuous_id.const_mul _).add continuous_const)
    refine ho.mem_nhds ?_
    change c y - ε < a y * y + b y
    rw [heq]
    linarith
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover U fun y _ => hu y
  refine ⟨s, a, b, fun i x => hle i x (mem_univ _), fun x hx => ?_⟩
  obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨i, hi, le_of_lt hx'⟩

/-- A finite family of supporting lines, with at least two slopes. -/
theorem finite_lines (hc : ConvexOn ℝ univ c) (hK : IsCompact K) (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (a b : I → ℝ), (∃ i j, a i ≠ a j) ∧
      (∀ i, ∀ x ∈ K, a i * x + b i ≤ c x) ∧ ∀ x ∈ K, ∃ i, c x - ε ≤ a i * x + b i := by
  obtain ⟨s, a, b, hle, hnear⟩ := finite_support hc hK he
  have hcont := continuous_of_convex hc
  obtain ⟨m, hm⟩ := hK.bddBelow_image hcont.continuousOn
  obtain ⟨n, hn⟩ := hK.bddBelow_image (hcont.sub continuous_id).continuousOn
  let A := Sum.elim (fun i : ↥s => a i) (fun t : Bool => if t then (1:ℝ) else 0)
  let B := Sum.elim (fun i : ↥s => b i) (fun t : Bool => if t then n else m)
  refine ⟨↥s ⊕ Bool, inferInstance, A, B, ⟨.inr false, .inr true, zero_ne_one⟩, ?_, ?_⟩
  · rintro (i|t) x hx
    · exact hle i x
    · cases t
      · simpa [A, B] using (hm (mem_image_of_mem c hx) : m ≤ c x)
      · have h : n ≤ c x - x := hn ⟨x, hx, rfl⟩
        simpa [A, B] using (show x + n ≤ c x by linarith)
  · intro x hx
    obtain ⟨i, hi, h⟩ := hnear x hx
    exact ⟨.inl ⟨i, hi⟩, h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation
end
