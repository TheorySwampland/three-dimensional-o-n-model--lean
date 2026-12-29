module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Center
import Mathlib.Tactic.Linarith

/-! # Smooth cell tests invariant under the spatial group

A common average over signed permutations keeps each plateau
and the margin of strict support of the original smooth tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open Piece (Position Row)
open Bump (radius center)
open Critical Metric QFTInfra.Foundation

variable {q r : ℕ} {t : ℝ}

private theorem distance (g : Space) (j : Row q r) (x : Position) :
    dist (point g x) (center (row q r g j)) = dist x (center j) := by
  rw [center_row,← point_linear_apply,← point_linear_apply]
  exact (point_linear g).dist_map _ _

theorem shape (ht : 0 < t) (hR : 3*t < radius q r) :
    ∃ f, Bump.Shape t f ∧
      ∀ (g : Space) j x, f (row q r g j) (point g x) = f j x := by
  let b (j : Row q r) : ContDiffBump (center j) :=
    ⟨radius q r - t,radius q r - t/2,by linarith only [ht,hR],by linarith only [ht]⟩
  let D : ℝ := Fintype.card Space
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  let u (j : Row q r) (x : Position) :=
    D⁻¹ * ∑ g : Space, b (row q r g j) (point g x)
  have hs (j : Row q r) : tsupport (u j) ⊆ closedBall (center j) (radius q r - t/2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hh
    apply hx
    refine (congrArg (D⁻¹ * ·) (Finset.sum_eq_zero (fun g _ => ?_))).trans (mul_zero _)
    by_contra h
    have ha := (b (row q r g j)).tsupport_eq.subset (subset_tsupport _ h)
    rw [mem_closedBall,distance] at ha
    exact hh (mem_closedBall.mpr ha)
  have hk (j : Row q r) : HasCompactSupport (u j) :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (hs j)
  have hd (j : Row q r) : ContDiff ℝ (⊤ : ℕ∞) (u j) := by
    exact contDiff_const.mul (ContDiff.sum fun g _ =>
      (b (row q r g j)).contDiff.comp (point_linear g).contDiff)
  let f (j : Row q r) : RealTest := (hk j).toSchwartzMap (hd j)
  refine ⟨f,⟨hk,fun j => (hs j).trans (closedBall_subset_ball
    (sub_lt_self _ (half_pos ht))),?_,?_⟩,?_⟩
  · intro j x
    change u j x ∈ Set.Icc (0:ℝ) 1
    refine ⟨mul_nonneg (inv_nonneg.mpr hD.le)
      (Finset.sum_nonneg fun _ _ => (b _).nonneg' _),?_⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ =>
      (b (row q r g j)).le_one (x := point g x))) (inv_nonneg.mpr hD.le)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact (inv_mul_cancel₀ hD.ne').le
  · intro j x hx
    change u j x = 1
    have he (g : Space) : b (row q r g j) (point g x) = 1 := by
      apply (b _).one_of_mem_closedBall
      rwa [mem_closedBall,distance,dist_eq_norm]
    simp only [u,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ hD.ne'
  intro g j x
  change u (row q r g j) (point g x) = u j x
  apply congrArg (D⁻¹ * ·)
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun s => ?_
  change b (row q r s (row q r g j)) (point s (point g x)) =
    b (row q r (s*g) j) (point (s*g) x)
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
