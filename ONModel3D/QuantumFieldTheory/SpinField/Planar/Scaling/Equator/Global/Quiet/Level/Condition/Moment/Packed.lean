module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Chain the local event estimates over a packing of the bounded
observation. A chain costs at most the square of the scale ratio
because every part of the observation is sparse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config Weight)
open Equator.Prior.Sheet (Thin Tame)
open Equator.Window.Bridge (in_cube)
open Turn (Weak tilted ensemble)
open Block (energy)
open Chain (pack piece)

variable {ν : ProbabilityMeasure Config} {Q : ℝ}

theorem gain_add (w : Weight) (J X Y T : Finset Site) :
    gain w J (X ∪ Y) T =
      fun σ => gain w J X T σ + gain w (J ∪ X) (Y \ (J ∪ X)) T σ := by
  funext σ
  unfold gain
  rw [union_sdiff_self_eq_union,← union_assoc]
  ring

theorem packed (hν : IsFreeBoundaryState betaChi ν) (hQ : 0 ≤ Q) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ C ∧
    ∀ {R N : ℕ} {Λ J P T : Finset Site} {f : ↥Λ → ℝ} {m : ℝ},
      2 ≤ R → R ≤ N → 0 ≤ f → 0 ≤ m → energy ν m (80*R) ≤ 1 → J ∪ P ∪ T ⊆ Λ →
      (∀ E ⊆ J ∪ P, Thin E Q) → P ⊆ move 0 (box N) → (∀ x ∈ P, Weak f m R x) →
      (∀ x ∈ P, ∀ y ∈ T, 4*(R:ℝ) < dist x y) →
      Tame (ensemble (tilted f)).toMeasure (gain (tilted f) J P T) (C*((N:ℝ)/R)^2) δ := by
  obtain ⟨δ,C,hδ,hδ',hC,hs⟩ := single hν hQ
  refine ⟨δ,2*Q*C+1,hδ,hδ',le_add_of_nonneg_left (by positivity),?_⟩
  intro R N Λ J P T f m hR hN hf hm he hΛ hj hp hw hd
  obtain ⟨I,hI,hcov,hcard⟩ := pack hR hN hp fun _ h => hj _ (h.trans subset_union_right)
  have hh (E : Finset Site) (hE : E ⊆ I) :
      Tame (ensemble (tilted f)).toMeasure (gain (tilted f) J (E.biUnion (piece P R)) T)
        (E.card * C) δ := by
    induction E using Finset.induction_on with
    | empty =>
      have hz : gain (tilted f) J ∅ T = fun _ => 0 := by
        funext σ
        simp only [gain,union_empty]
        ring
      rw [biUnion_empty,hz,card_empty,Nat.cast_zero,zero_mul]
      exact Tame.zero
    | insert x E hx ih =>
      obtain ⟨hxi,hEi⟩ := insert_subset_iff.mp hE
      have hxP := hI hxi
      have hsub : J ∪ E.biUnion (piece P R) ⊆ J ∪ P :=
        union_subset_union (Subset.refl _) (biUnion_subset.mpr fun _ _ => inter_subset_left)
      have ht : Disjoint T (move x (box (4*R))) := by
        refine disjoint_left.mpr fun y hy hy' => ?_
        have h := in_cube.mp hy'
        rw [dist_comm,Nat.cast_mul,Nat.cast_ofNat] at h
        exact (hd x hxP y hy).not_ge h
      have hstep := hs (c := x) (by omega) hf hm he (hw x hxP).room (hw x hxP).bound
        (hsub.trans (subset_union_left.trans hΛ)) (hj _ (inter_subset_left.trans hsub))
        (sdiff_subset.trans (inter_subset_right : piece P R x ⊆ move x (box R))) sdiff_disjoint
        (subset_union_right.trans hΛ) ht
      rw [biUnion_insert,union_comm (piece P R x),gain_add,card_insert_of_notMem hx]
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (ih hEi).add hstep
  have hc := hh I (Subset.refl _)
  rw [hcov] at hc
  refine hc.mono ?_ (by positivity) le_rfl hδ
  refine (mul_le_mul_of_nonneg_right hcard hC).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
