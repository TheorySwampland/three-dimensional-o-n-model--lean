module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Bundle

/-! Reconstruct an arbitrary sequence from the impulse columns and its exact recurrence defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open scoped Classical

private theorem triangle {E : Type} [AddCommMonoid E] (f : ℕ → ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n-i), f i j =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (n-j), f i j := by
  have he (v : ℕ → E) (i : ℕ) : ∑ j ∈ Finset.range (n-i), v j =
      ∑ j ∈ Finset.range n, if i+j < n then v j else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext; simp only [mem_range,mem_filter]; omega) fun _ _ => rfl
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [Nat.add_comm i j]

variable {ι J : Type} [CommRing J] [Fintype ι] [DecidableEq ι]
    (K D : ℕ → Matrix ι ι J)

structure Impulse : Prop where
  zero : D 0 = 1
  next : ∀ n, D (n+1) = ∑ j ∈ Finset.range (n+1), K j * D (n-j)

def restart (x : ℕ → ι → J) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), D (n-j) *ᵥ x j

variable {K D} (h : Impulse K D)

include h

theorem Impulse.restart_step (x : ℕ → ι → J) (n : ℕ) :
    restart D x n = x n + history K (restart D x) n := by
  rw [restart,Finset.sum_range_succ,Nat.sub_self,h.zero,one_mulVec,add_comm,history]
  refine congrArg (x n + ·) ?_
  have he (i) (hi : i ∈ Finset.range n) : D (n-i) *ᵥ x i =
      ∑ j ∈ Finset.range (n-i), K j *ᵥ D (n-1-j-i) *ᵥ x i := by
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega,h.next,Matrix.sum_mulVec]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_mulVec,show n-1-i-j = n-1-j-i by omega]
  rw [sum_congr rfl he,triangle (fun i j => K j *ᵥ D (n-1-j-i) *ᵥ x i)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [restart,Matrix.mulVec_sum,show n-1-j+1 = n-j by omega]

theorem Impulse.restart_defect (x : ℕ → ι → J) :
    restart D (x - history K x) = x := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [h.restart_step,Pi.sub_apply]
    have he : history K (restart D (x-history K x)) n = history K x n := by
      unfold history
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      exact congrArg (K j *ᵥ ·) (ih (n-1-j) (by omega))
    rw [he,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
