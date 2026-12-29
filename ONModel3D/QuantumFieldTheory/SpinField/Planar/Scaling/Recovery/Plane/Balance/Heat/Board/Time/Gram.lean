module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Mode
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
import Mathlib.Tactic.Ring

/-! The time-face pairing reshuffles the Gram matrix of one
activity slab. Its squared contraction cost is the doubled heat trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

def edge (V : Matrix (I × K) (J × J) ℝ) (x : (J × J) × (J × J)) : Matrix I I ℝ :=
  fun i j => ∑ l : K, V (i,l) (x.1.1,x.2.1) * V (j,l) (x.1.2,x.2.2)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem mul_lift (Z : Matrix I I ℝ) (V : Matrix (I × K) (J × J) ℝ)
    (i : I) (l : K) (b : J × J) :
    ((Z ⊗ₖ (1 : Matrix K K ℝ)) * V) (i,l) b = ∑ j, Z i j * V (j,l) b := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem trace_edge (V : Matrix (I × K) (J × J) ℝ) (Z : Matrix I I ℝ)
    (x : (J × J) × (J × J)) :
    (edge V x * Z).trace =
      (Vᵀ * (Z ⊗ₖ (1 : Matrix K K ℝ)) * V) (x.1.2,x.2.2) (x.1.1,x.2.1) := by
  calc
    _ = ∑ i, ∑ j, ∑ l : K,
        V (i,l) (x.1.1,x.2.1) * V (j,l) (x.1.2,x.2.2) * Z j i := by
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,edge,Finset.sum_mul]
    _ = ∑ j, ∑ l : K, ∑ i,
        V (j,l) (x.1.2,x.2.2) * (Z j i * V (i,l) (x.1.1,x.2.1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_prod_type]
      simp only [Matrix.transpose_apply,mul_lift,Finset.mul_sum]

theorem bound (V : Matrix (I × K) (J × J) ℝ) {T : Matrix (J × J) (J × J) ℝ}
    (hT : T.IsHermitian) (L : ℕ)
    (hv : ∀ a b c d : J, (Vᵀ * V) (a,b) (c,d) = (T^L) (a,c) (b,d)) :
    Board.Bound (edge V) (T^(2*L)).trace := by
  intro Z hZ
  let R := Z ⊗ₖ (1 : Matrix K K ℝ)
  have hOne : ‖(1 : Matrix K K ℝ)‖ ≤ 1 := by
    rw [← l2_opNorm_toEuclideanCLM,map_one]
    exact ContinuousLinearMap.norm_id_le
  have hR : ‖R‖ ≤ 1 := kron_contraction hZ hOne
  let e := Equiv.prodProdProdComm J J J J
  have hprod (M : Matrix (J × J) (J × J) ℝ) :
      (∑ x : (J × J) × (J × J), M x.1 x.2 ^ 2) = ∑ i, ∑ j, M i j ^ 2 :=
    Fintype.sum_prod_type _
  have hsum : (∑ x, (edge V x * Z).trace ^ 2) =
      ∑ i, ∑ j, (Vᵀ * R * V) i j ^ 2 := by
    rw [← hprod (Vᵀ * R * V)]
    refine Fintype.sum_equiv (e.trans (Equiv.prodComm (J × J) (J × J))) _ _ fun x => ?_
    exact congrArg (· ^ 2) (trace_edge V Z x)
  have htime : (∑ i, ∑ j, (Vᵀ * V) i j ^ 2) =
      ∑ i, ∑ j, (T^L) i j ^ 2 := by
    rw [← hprod (Vᵀ * V),← hprod (T^L)]
    refine Fintype.sum_equiv e _ _ ?_
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact congrArg (· ^ 2) (hv a b c d)
  have hsymm : (T^L)ᵀ = T^L := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hT.pow L).eq
  have htrace : (∑ i, ∑ j, (T^L) i j ^ 2) = (T^(2*L)).trace := by
    rw [Nat.mul_comm 2 L,pow_mul,pow_two,Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diag_apply,Matrix.mul_apply,pow_two]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : (T^L) j i = (T^L) i j := congrArg (fun M : Matrix (J × J) (J × J) ℝ => M i j) hsymm
    rw [he]
  rw [hsum,← htrace,← htime]
  exact Board.gram V hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
end
