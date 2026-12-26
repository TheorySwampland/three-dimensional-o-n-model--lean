module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Graph.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain.First
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorOrder

/-! In the doubled graph, removing the vertical edges increases the
relative weight of every horizontal prefix. The two orientations each
have jump rate v. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E]

/-- Increasing the couplings while keeping the incidences fixed
decreases the ratio of the residual vacuum to the full vacuum. -/
theorem vacuum_increase (G H : Graph I E) (hl : G.left = H.left) (hr : G.right = H.right)
    (hc : G.coupling ≤ H.coupling) (r : I → ℝ) (_hr : 0 ≤ r) (hR : r ≤ 1) :
    vacuum H r * vacuum G 1 ≤ vacuum G r * vacuum H 1 := by
  have he : H.charge = G.charge := by
    funext e
    rw [Graph.charge,Graph.charge,hl,hr]
  have hm : G.weaken r ≤ H.weaken r := by
    intro e
    unfold Graph.weaken
    rw [hl,hr]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hc e) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  unfold vacuum
  rw [he]
  refine OrderedPhase.Radial.rotor_partition_lattice G.charge (G.weaken_nonneg r)
    hm (G.weaken_mono hR) ?_
  intro e
  simp only [Pi.sub_apply,Graph.weaken_one,Graph.weaken,hl,hr,← sub_mul]
  have hu (i : I) : Real.sqrt (r i) ≤ 1 := Real.sqrt_le_one.mpr (hR i)
  have hp := sub_nonneg.mpr (hc e)
  exact (mul_le_of_le_one_right (mul_nonneg hp (Real.sqrt_nonneg _)) (hu _)).trans
    (mul_le_of_le_one_right hp (hu _))

variable (g : Graph I E) (v : I → ℝ) (hv : 0 ≤ v)
include hv

theorem vacuum_le (r : Bool × I → ℝ) (hr : 0 ≤ r) (hR : r ≤ 1) :
    vacuum (double g v hv) r * vacuum (double g 0 le_rfl) 1 ≤
      vacuum (double g 0 le_rfl) r * vacuum (double g v hv) 1 :=
  vacuum_increase (double g 0 le_rfl) (double g v hv) rfl rfl (double_mono g le_rfl hv) r hr hR

variable [DecidableEq I]

private theorem jump (i j : Bool × I) :
    (double g v hv).jump i j = (double g 0 le_rfl).jump i j +
      if (!i.1,i.2) = j then v i.2 else 0 := by
  rw [Prediction.jump_sum, Prediction.jump_sum, Fintype.sum_sum_type,Fintype.sum_sum_type,
    add_assoc]
  refine congrArg₂ (· + ·) rfl ?_
  rcases i with ⟨_ | _,i⟩ <;> rcases j with ⟨_ | _,j⟩ <;>
    simp [double,ite_and,two_mul]

theorem jump_row (i : Bool × I) (f : Bool × I → ℝ) :
    (∑ j, (double g v hv).jump i j * f j) =
      (∑ j, (double g 0 le_rfl).jump i j * f j) + v i.2 * f (!i.1,i.2) := by
  simp only [jump g v hv,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

/-- The full response in terms of the uncoupled two-layer response. -/
theorem vertical (a b : Bool × I) :
    response (double g v hv) 1 a b ≤ response (double g 0 le_rfl) 1 a b +
      ∑ i : Bool × I, response (double g 0 le_rfl) 1 a i * v i.2 *
        response (double g v hv) 1 (!i.1,i.2) b :=
  first (double g 0 le_rfl) (double g v hv) (fun i => v i.2)
    (fun i => (!i.1,i.2)) b (fun i => hv i.2) (vacuum_le g v hv) (jump_row g v hv) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
