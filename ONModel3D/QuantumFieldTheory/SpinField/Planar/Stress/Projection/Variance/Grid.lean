module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Gradient
import Mathlib.Tactic.Linarith

/-!
# Weighted sums on a rectangular sublattice

The first two directions are normal to odd mirrors. On each line in
the remaining direction, an odd mirror bounds variance by a transverse
difference. Split that difference into two diagonal increments whose
normal heights are suitable for the weighted gradient estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
    {F G : Configuration S → ℝ} {N p : ℕ} {n : Normal}

namespace OddLayer

omit [IsFiniteMeasure μ] in
theorem smul (h : OddLayer μ n p F) (c : ℝ) : OddLayer μ n p (c • F) := by
  obtain ⟨A, hA, ha, hf⟩ := h.slab
  refine ⟨⟨A, hA, ha, hf.smul c⟩, ?_⟩
  change c • n.reflect 0 F = _
  rw [h.odd, smul_neg]

omit [IsFiniteMeasure μ] in
theorem tangent (h : OddLayer μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : n.ht a = 0) : OddLayer μ n p (shift a F) := by
  obtain ⟨A, hA, hh, hf⟩ := h.slab
  refine ⟨⟨_, hA.image _, ?_, hf.shift_image hμ a⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [map_add, ha, zero_add] using hh x hx
  · rw [Normal.reflect_shift, ha, sub_zero, h.odd]
    rfl

omit [IsFiniteMeasure μ] in
theorem sum {U : ℕ → Configuration S → ℝ} (h : ∀ i, OddLayer μ n p (U i)) (N : ℕ) :
    OddLayer μ n p (∑ i ∈ range N, U i) := by
  choose A hA ha hf using fun i => (h i).slab
  refine ⟨⟨⋃ i ∈ (range N : Set ℕ), A i,
    (range N).finite_toSet.biUnion (fun i _ => hA i), ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hx
    exact ha i _ hi
  · exact IsLocalL2.sum fun i hi => (hf i).mono (Set.subset_biUnion_of_mem hi)
  · have he : n.reflect 0 (∑ i ∈ range N, U i) =
        ∑ i ∈ range N, n.reflect 0 (U i) := by
      funext ω
      simp [Normal.reflect]
    simp only [he, fun i => (h i).odd, sum_neg_distrib]

omit [IsFiniteMeasure μ] in
theorem weighted (h : OddLayer μ n p F) (hμ : IsReflectionPositiveState μ)
    {a : Site} (ha : n.ht a = 0) (N : ℕ) (q : ℕ → ℝ) :
    OddLayer μ n p (Spatial.weighted a N q F) :=
  sum (fun i => (h.smul (q i)).tangent hμ
    (show n.ht (i • a) = 0 by rw [map_nsmul, ha, smul_zero])) N

end OddLayer

theorem line_from_split (hμ : IsReflectionPositiveState μ)
    (h : OddLayer μ n p F) {a : Site} (ha : n.ht a = 0)
    {m l : Normal} {s : ℕ} (hm : Slab μ m s F) (hl : Slab μ l s F)
    (h₁ : |m.ht a| = 2 * (s : ℤ)) (h₂ : |l.ht a| = 2 * (s : ℤ))
    (he : p • n.v = s • m.v + s • l.v) (N : ℕ) (q : ℕ → ℝ) :
    variance (weighted a N q F) μ ≤
      64 * variance F μ * ∑ i ∈ range N, q i ^ 2 := by
  have hu := h.weighted hμ ha N q
  have hv := hu.increment_lower hμ
  rw [he] at hv
  have hb := hv.trans (var_incr_add hμ _ _ hu.slab.mem)
  linarith only [hb, weighted_gradient hμ hm h₁ N q, weighted_gradient hμ hl h₂ N q]

def grid (v w a : Site) (N : ℕ) (q : ℕ → ℕ → ℕ → ℝ) (F : Configuration S → ℝ) :
    Configuration S → ℝ :=
  ∑ i ∈ range N, shift (i • v) (∑ j ∈ range N, shift (j • w) (weighted a N (q i j) F))

theorem grid_variance (hμ : IsReflectionPositiveState μ)
    {m : Normal} (h : OddLayer μ n p F) (g : OddLayer μ m p F)
    {a : Site} (hw : n.ht m.v = 0) (ha : n.ht a = 0) (hb : m.ht a = 0)
    (hh : ∀ (N : ℕ) (q : ℕ → ℝ), variance (weighted a N q F) μ ≤
      64 * variance F μ * ∑ i ∈ range N, q i ^ 2) (N : ℕ) (q : ℕ → ℕ → ℕ → ℝ) :
    variance (grid (p • n.v) (p • m.v) a N q F) μ ≤
      1024 * variance F μ * ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, q i j k ^ 2 := by
  let U (i j : ℕ) := weighted a N (q i j) F
  let V (i : ℕ) := ∑ j ∈ range N, shift (j • (p • m.v)) (U i j)
  have hg (i j : ℕ) : OddLayer μ m p (U i j) := g.weighted hμ hb N (q i j)
  have hf (i : ℕ) : OddLayer μ n p (V i) :=
    OddLayer.sum (fun j => (h.weighted hμ ha N (q i j)).tangent hμ
      (show n.ht (j • (p • m.v)) = 0 by rw [map_nsmul, map_nsmul, hw, smul_zero, smul_zero])) N
  have hV (i : ℕ) : variance (V i) μ ≤
      4 * (64 * variance F μ * ∑ j ∈ range N, ∑ k ∈ range N, q i j k ^ 2) := by
    refine (OddLayer.variance_sum hμ (hg i) N).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [mul_sum]
    exact sum_le_sum fun j _ => hh N (q i j)
  have hW := sum_le_sum (s := range N) (fun i _ => hV i)
  rw [← mul_sum, ← mul_sum] at hW
  exact (OddLayer.variance_sum hμ hf N).trans
    ((mul_le_mul_of_nonneg_left hW (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial
end
