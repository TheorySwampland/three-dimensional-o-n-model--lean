module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix.Action

/-! Fixed digit matrices act on the actual whole plane. The strong
finite-window representation respects sums of matrix units and
products on disjoint supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.MatrixAction

open Filter Finset Matrix MeasureTheory
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}
variable (hν : IsFreeBoundaryState betaChi ν)

attribute [local irreducible] action

set_option maxHeartbeats 900000 in
theorem action_sum (M : Matrix (Row s) (Row s) ℂ) :
    action hν M = ∑ x, ∑ y, M x y • action hν (Matrix.single x y 1) := by
  classical
  symm
  apply action_unique hν
  intro l v
  have ht : Tendsto (fun p : Index => ∑ x : Row s, ∑ y : Row s, ‖M x y‖ *
      ‖Edge.Coarse.act s (Matrix.single x y 1) p (Plane.restrict ν p v) -
        Plane.restrict ν p (action hν (Matrix.single x y 1) v)‖) (mesh l) (𝓝 0) := by
    have h := tendsto_finsetSum (univ : Finset (Row s)) fun x _ =>
      tendsto_finsetSum (univ : Finset (Row s)) fun y _ =>
        (action_limit hν (Matrix.single x y 1) l v).const_mul ‖M x y‖
    simpa only [mul_zero,sum_const_zero] using h
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Edge.Coarse.eventually_total hν l s] with p hp
  have hM : M = ∑ x : Row s, ∑ y : Row s, M x y • Matrix.single x y 1 := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single M
  have hA : Edge.Coarse.act s M p =
      ∑ x : Row s, ∑ y : Row s, M x y • Edge.Coarse.act s (Matrix.single x y 1) p := by
    simp only [Edge.Coarse.act_of_subset _ hp,← Edge.regionHom_apply]
    nth_rw 1 [hM]
    simp only [map_sum,map_smul]
  rw [hA]
  simp only [sum_apply,smul_apply,map_sum,map_smul,
    ← sum_sub_distrib,← smul_sub]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun y _ => norm_smul _ _)

set_option maxHeartbeats 1200000 in
include hν in
private theorem compatible_join (hd : Disjoint s t)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ)
    (T S : Plane.Whole ν →L[ℂ] Plane.Whole ν)
    (hT : ∀ (l : Filter ℕ) (v : Plane.Whole ν),
      Tendsto (fun p => ‖Edge.Coarse.act s M p (Plane.restrict ν p v) -
        Plane.restrict ν p (T v)‖) (mesh l) (𝓝 0))
    (hS : ∀ (l : Filter ℕ) (v : Plane.Whole ν),
      Tendsto (fun p => ‖Edge.Coarse.act t N p (Plane.restrict ν p v) -
        Plane.restrict ν p (S v)‖) (mesh l) (𝓝 0))
    (l : Filter ℕ) (v : Plane.Whole ν) :
    Tendsto (fun p => ‖Edge.Coarse.act (s ∪ t) (join hd M N) p (Plane.restrict ν p v) -
      Plane.restrict ν p ((T * S) v)‖) (mesh l) (𝓝 0) := by
  let u := S v
  let z := T u
  let R (p : Index) := Plane.restrict ν p
  let A (p : Index) := Edge.Coarse.act s M p
  let B (p : Index) := Edge.Coarse.act t N p
  have ht := ((hS l v).const_mul ‖M‖).add (hT l u)
  simp only [mul_zero,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Edge.Coarse.eventually_total hν l (s ∪ t)] with p hp
  change ‖Edge.Coarse.act (s ∪ t) (join hd M N) p (R p v) - R p z‖ ≤
    ‖M‖*‖B p (R p v)-R p u‖ + ‖A p (R p u)-R p z‖
  rw [wave_join (p := p) hd hp M N]
  change ‖A p (B p (R p v))-R p z‖ ≤ _
  have hb : ‖A p (B p (R p v))-A p (R p u)‖ ≤ ‖M‖*‖B p (R p v)-R p u‖ := by
    rw [← map_sub]
    exact ((A p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Edge.Coarse.act_bound M p) (norm_nonneg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A p (R p u)) _).trans (add_le_add_left hb _)

theorem action_join (hd : Disjoint s t) (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    action hν (join hd M N) = action hν M * action hν N :=
  (action_unique hν (join hd M N) _ (compatible_join hν hd M N (action hν M) (action hν N)
    (action_limit hν M) (action_limit hν N))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.MatrixAction
end
