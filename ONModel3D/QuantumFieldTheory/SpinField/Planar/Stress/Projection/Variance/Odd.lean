module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Row
import Mathlib.Tactic.Linarith

/-!
# Summing mutually parallel odd layers

Each individual layer has nonpositive covariances with its translates.
The same bound, with an absolute constant, holds for sums in which the
entire tangential pattern varies from one layer to the next.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
    {F G : Configuration S → ℝ} {N p : ℕ} {n : Normal}

structure OddLayer (μ : Measure (Configuration S)) (n : Normal) (p : ℕ)
    (F : Configuration S → ℝ) : Prop where
  slab : Slab μ n p F
  odd : n.reflect 0 F = -F

namespace OddLayer

omit [IsFiniteMeasure μ] in
theorem shift_eq (h : OddLayer μ n p F) (k : ℕ) :
    shift (k • n.v) F = n.reflect (k : ℤ) (-F) := by
  rw [← h.odd, Normal.reflect_reflect, sub_zero, natCast_zsmul]

theorem increment_lower (h : OddLayer μ n p F) (hμ : IsReflectionPositiveState μ) :
    2 * variance F μ ≤ variance (incr (p • n.v) F) μ := by
  have hh := h.slab.lower_nonneg hμ (d := p) le_rfl
  rw [var_incr_eq hμ _ h.slab.mem, h.shift_eq]
  change _ ≤ 2 * (variance F μ - covariance F (-(n.reflect p F)) μ)
  rw [covariance_neg_right]
  unfold Normal.reflectedCov at hh
  linarith only [hh]

private def cost (μ : Measure (Configuration S)) (n : Normal) (p : ℕ)
    (F : Configuration S → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then variance F μ else n.reflectedCov μ (k*p : ℕ) F

private theorem cost_nonneg (h : OddLayer μ n p F) (hμ : IsReflectionPositiveState μ)
    (k : ℕ) : 0 ≤ cost μ n p F k := by
  cases k with
  | zero => exact variance_nonneg _ _
  | succ k =>
    simp only [cost, Nat.succ_ne_zero, ite_false]
    exact h.slab.lower_nonneg hμ (by exact_mod_cast Nat.le_mul_of_pos_left p k.succ_pos)

private theorem cost_sum (h : OddLayer μ n p F) (hμ : IsReflectionPositiveState μ)
    (N : ℕ) : (∑ k ∈ range N, cost μ n p F k) ≤ 2 * variance F μ := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N))
    (fun i _ _ => h.cost_nonneg hμ i)).trans ?_
  rw [sum_range_succ']
  simp only [cost, Nat.succ_ne_zero, ite_false, ite_true]
  linarith only [h.slab.odd_reflection_sum hμ h.odd N, variance_nonneg F μ]

private theorem crossed (h : OddLayer μ n p F) (g : OddLayer μ n p G)
    (hμ : IsReflectionPositiveState μ) (k : ℕ) (hk : 0 < k) :
    2 * covariance F (shift (k • (p • n.v)) G) μ ≤
      cost μ n p F k + cost μ n p G k := by
  have hs : Slab μ n p (F - -G) := by
    obtain ⟨A, hA, ha, hF⟩ := h.slab
    obtain ⟨B, hB, hb, hG⟩ := g.slab
    exact ⟨A ∪ B, hA.union hB, fun x hx => hx.elim (ha x) (hb x),
      (hF.mono Set.subset_union_left).sub (hG.neg.mono Set.subset_union_right)⟩
  have he : n.reflectedCov μ (k*p : ℕ) (-G) = n.reflectedCov μ (k*p : ℕ) G := by
    change covariance (-G) (-(n.reflect (k*p : ℕ) G)) μ = _
    rw [covariance_neg_right, covariance_neg_left, neg_neg]
    rfl
  have hh := hs.lower_nonneg hμ (d := (k*p : ℕ))
    (by exact_mod_cast Nat.le_mul_of_pos_left p hk)
  rw [n.reflectedCov_sub hμ _ h.slab.mem g.slab.mem.neg, he] at hh
  rw [cost, cost, ite_eq_right hk.ne', ite_eq_right hk.ne', ← mul_smul, g.shift_eq]
  exact sub_nonneg.mp hh

theorem variance_sum (hμ : IsReflectionPositiveState μ)
    {U : ℕ → Configuration S → ℝ} (hu : ∀ i, OddLayer μ n p (U i)) (N : ℕ) :
    variance (∑ i ∈ range N, shift (i • (p • n.v)) (U i)) μ ≤
      4 * ∑ i ∈ range N, variance (U i) μ := by
  have hb (i j k : ℕ) (he : k = j-i) (hij : i ≤ j) :
      2 * covariance (U i) (shift (k • (p • n.v)) (U j)) μ ≤
        cost μ n p (U i) k + cost μ n p (U j) k := by
    by_cases hk : k = 0
    · have : i = j := by omega
      subst j k
      simp [cost, covariance_self (hu i).slab.mem.aemeasurable, two_mul]
    · exact (hu i).crossed (hu j) hμ k (Nat.pos_of_ne_zero hk)
  refine (line_quadratic hμ _ U (fun i => (hu i).slab.mem) _
    (fun i => (hu i).cost_nonneg hμ) hb N).trans ?_
  have hh := sum_le_sum (s := range N) (fun i _ => (hu i).cost_sum hμ N)
  rw [← mul_sum] at hh
  linarith only [hh]

end OddLayer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial
end
