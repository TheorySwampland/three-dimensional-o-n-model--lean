module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed

/-! # Algebraic operations on fixed digit operators -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory StatisticalMechanics Matrix
open Light.Plane (Whole restrict)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Recovery.Plane.Sheet.Mirror.MatrixAction (join action_join digit_eq_action action_smul action_sum)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

attribute [local irreducible] Light.Plane.restrict digit

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
  {s t : Finset Bit}

theorem digit_join (hd : Disjoint s t)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    digit hν (s ∪ t) (join hd M N) = digit hν s M * digit hν t N := by
  simp only [digit_eq_action, action_join]

theorem digit_sum (M : Matrix (Row s) (Row s) ℂ) :
    digit hν s M = ∑ x, ∑ y, M x y • digit hν s (Matrix.single x y 1) := by
  rw [digit_eq_action hν s M, action_sum hν M]
  simp only [digit_eq_action]

theorem digit_smul (z : ℂ) (M : Matrix (Row s) (Row s) ℂ) :
    digit hν s (z • M) = z • digit hν s M := by
  simp only [digit_eq_action, action_smul]

set_option maxHeartbeats 900000 in
theorem digit_add (M N : Matrix (Row s) (Row s) ℂ) :
    digit hν s (M + N) = digit hν s M + digit hν s N := by
  refine digit_unique hν s (M + N) _ fun l x => ?_
  have h := (digit_strong hν s M l x).add (digit_strong hν s N l x)
  rw [zero_add] at h
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [Coarse.eventually_total hν l s] with p hp
  simp only [Coarse.act_of_subset _ hp, ← regionHom_apply, map_add, _root_.add_apply,
    add_sub_add_comm]
  exact norm_add_le _ _

set_option maxHeartbeats 900000 in
theorem digit_mul (M N : Matrix (Row s) (Row s) ℂ) :
    digit hν s (M * N) = digit hν s M * digit hν s N := by
  refine digit_unique hν s (M * N) _ fun l x => ?_
  let y := digit hν s N x
  let z := digit hν s M y
  let R (p : Index) := restrict ν p
  let A (p : Index) := Coarse.act s M p
  let B (p : Index) := Coarse.act s N p
  have ht := ((digit_strong hν s N l x).const_mul ‖M‖).add (digit_strong hν s M l y)
  simp only [mul_zero, zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Coarse.eventually_total hν l s] with p hp
  have he : Coarse.act s (M * N) p = A p * B p := by
    simp only [A, B, Coarse.act_of_subset _ hp, ← regionHom_apply, map_mul]
  change ‖Coarse.act s (M * N) p (R p x) - R p z‖ ≤
    ‖M‖ * ‖B p (R p x) - R p y‖ + ‖A p (R p y) - R p z‖
  rw [he]
  change ‖A p (B p (R p x)) - R p z‖ ≤ _
  have hb : ‖A p (B p (R p x)) - A p (R p y)‖ ≤ ‖M‖ * ‖B p (R p x) - R p y‖ := by
    rw [← map_sub]
    exact ((A p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Coarse.act_bound M p) (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A p (R p y)) _).trans (add_le_add_left hb _)

/-- Extending a finite matrix by the identity on additional digit sites
leaves its represented whole-plane operator unchanged. -/
theorem digit_extend (h : s ⊆ t) (M : Matrix (Row s) (Row s) ℂ) :
    digit hν t ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row t)).symm (Wave.onRegion h M)) =
      digit hν s M := by
  refine digit_unique hν t _ _ fun l x => ?_
  refine (digit_strong hν s M l x).congr' ?_
  filter_upwards [Coarse.eventually_total hν l t] with p hp
  rw [Coarse.act_of_subset M (h.trans hp), Coarse.act_of_subset _ hp, onRegion_trans]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
