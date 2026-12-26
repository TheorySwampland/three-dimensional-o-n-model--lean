module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair.Direction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Dipole

/-! The two-probe bound of endpoint/perturb.md (3). After the exact
cancellation of the double direct pairing, at most one factor of the
bare correlation remains. The two probe sites may coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : NonGaussian.Bridge.Graph I E}
  {v a b : I → ℝ} {hv : 0 ≤ v} {r : ℝ}
  {P N : List (Bool × I)} {S : Set I} {i j : I}

theorem Frame.pair_le (h : Frame g v hv a b r P N S) (hr : 0 < r)
    (hi : i ∈ S) (hj : j ∈ S) :
    insert g v P N (Response.physicalPair (response g 1 i j) i j) ≤
      mass g v * fee (P.length + N.length) * load a b P N *
        (response g 1 i j + r ^ 2) * r ^ 2 := by
  have hs := (sq_pos_of_pos hr).le
  have hg := response_nonneg g 1 i j
  have cross (c d : Bool) (hne : c ≠ d) :
      Pair.dipole g v P N (c,i) (d,j) ≤ Pair.budget g v a b P N * r ^ 2 :=
    (cross_dipole_upper (x := (c,i)) (y := (d,j)) h hi hj hne).trans
      (mul_le_mul_of_nonneg_right (Pair.one_budget h) hs)
  rw [Pair.expand]
  refine (Pair.cancel hg (Pair.budget_nonneg h) (Pair.overlap_le h hi hj)
    (Pair.common_le h hi hj) (dipole_lower g v hv P N i j true)
    (dipole_lower g v hv P N i j false) (cross true false (by decide))
    (cross false true (by decide))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Pair.budget_fee h) (add_nonneg hg hs)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
