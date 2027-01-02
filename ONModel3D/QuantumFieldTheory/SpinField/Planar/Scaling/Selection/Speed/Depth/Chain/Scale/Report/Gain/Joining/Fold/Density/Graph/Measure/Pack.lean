module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! At a fixed relative separation only a bounded number of physical points can lie in a common sphere. The bound is independent of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Metric Finset
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open scoped Classical
variable {ε : ℝ}

theorem packing (hε : 0 < ε) :
    ∃ P : ℕ, ∀ {I : Type} (s : Finset I) (f : I → Point 2) (z : Point 2) (r : ℝ),
      0 < r → (∀ i ∈ s, radius (f i-z) ≤ r) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ε*r < radius (f i-f j)) → s.card ≤ P := by
  obtain ⟨U,_,hU,hh⟩ := (isCompact_closedBall (0:Space) 1).finite_cover_balls (half_pos hε)
  let T := hU.toFinset
  refine ⟨T.card,?_⟩
  intro I s f z r hr hf hd
  let g := fun i : ↥s => r⁻¹ • (center (f i)-center z)
  have hg (i : ↥s) : ∃ y : ↥T, dist (g i) y < ε/2 := by
    have h : g i ∈ closedBall 0 1 := by
      rw [mem_closedBall,dist_zero_right]
      unfold g
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,← dist_eq_norm,dist_center]
      exact (inv_mul_le_iff₀ hr).mpr ((hf i i.property).trans_eq (mul_one _).symm)
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hh h)
    obtain ⟨hmem,hball⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y,hU.mem_toFinset.mpr hmem⟩,hball⟩
  choose p hp using hg
  have hi : Function.Injective p := by
    intro i j he
    by_contra hn
    have ht := dist_triangle (g i) (p i) (g j)
    rw [dist_comm (p i : Space) (g j),he] at ht
    have h₁ := hp i
    rw [he] at h₁
    have h₂ : dist (g i) (g j) < ε := by linarith only [ht,h₁,hp j]
    unfold g at h₂
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le,← dist_eq_norm,dist_center,
      inv_mul_lt_iff₀ hr,mul_comm r] at h₂
    exact h₂.not_ge (hd i i.property j j.property (Subtype.val_injective.ne hn)).le
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective p hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
