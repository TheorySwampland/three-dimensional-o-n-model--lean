module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

/-! The common loop operator expanded by the number of removed
edges and by the remaining bond multiplicities. There are no
amplitude integrals left in the coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica

open StatisticalMechanics PhaseDiagram Susceptibility.Average
open Current.Field.Pair.Tape (Half At Bits place pointing local_flux accepts copies copies_nonneg)
open Current.Field.Trail (Weight Radius cut cut_apply full)
open XY.Current.Label (sign)
open Rotor (extend)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

/-- Coefficient at a specified number of jumps and a specified table
of remaining physical edge counts. -/
def contribution (i : V) (A B : V → ℤ) (k : ℕ) (n : E ⊕ V → ℕ) :=
  walk R i (amount R n A B) k i 0 (visits R n (A-B))

theorem contribution_eq (i : V) (A B : V → ℤ) (k : ℕ) (n : E ⊕ V → ℕ) :
    contribution R i A B k n = term R i k i 0 full (pieces R A B n) :=
  (term_record R i k i 0 (amount R n A B) (visits R n (A-B))).symm

theorem contribution_nonneg (i : V) (A B : V → ℤ) (k : ℕ) (n : E ⊕ V → ℕ) :
    0 ≤ contribution R i A B k n := by
  rw [contribution_eq]
  exact term_nonneg R i k i 0 full (pieces_nonneg _ _ _ _)

theorem length_sum (i : V) (A B : V → ℤ) (h : B ≤ A) (k : ℕ) :
    HasSum (contribution R i A B k) (term R i k i 0 full (joint R A B)) :=
  (term_sum R (pieces_sum R A B h) i k i 0 full).congr_fun
    (fun n => contribution_eq R i A B k n)

theorem total (i : V) (A B : V → ℤ) (h : B ≤ A) :
    HasSum (fun p : ℕ × (E ⊕ V → ℕ) => contribution R i A B p.1 p.2)
      (lift R i (joint R A B) i 0 full) := by
  let f (p : ℕ × (E ⊕ V → ℕ)) := contribution R i A B p.1 p.2
  have hs := joint_summable R i A B i 0 full
  have hm := length_sum R i A B h
  have ht : Summable f := (summable_prod_of_nonneg (f := f)
    (fun p => contribution_nonneg R i A B p.1 p.2)).mpr
    ⟨fun k => (hm k).summable,hs.congr fun k => (hm k).tsum_eq.symm⟩
  have he : (∑' p, f p) = lift R i (joint R A B) i 0 full :=
    ht.tsum_prod.trans (tsum_congr fun k => (hm k).tsum_eq)
  rw [← he]
  exact ht.hasSum

theorem normalized (i : V) (A B : V → ℤ) (h : B ≤ A) :
    HasSum (fun p : ℕ × (E ⊕ V → ℕ) =>
      contribution R i A B p.1 p.2 / (unnormalized R A 1 * unnormalized R B 1))
      (loop R i A B) :=
  (total R i A B h).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Replica
end
