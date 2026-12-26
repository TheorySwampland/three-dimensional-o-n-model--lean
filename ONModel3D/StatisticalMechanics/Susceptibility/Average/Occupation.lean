module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Degree

/-! The identity for the opposite leg yields the fixed-charge degree bound
without estimating individual occupations on nearly absent edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian
open Bridge Bridge.Sector

namespace Degree

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : Bridge.Graph I E) {q : I → ℝ} {x o : I}

omit [Fintype I] in
theorem next_leg (x : I) (k : ℕ) :
    (Pi.single x (k+1) : I → ℕ) - Pi.single x 1 = Pi.single x k := by
  rw [Pi.single_add]
  funext y
  exact Nat.add_sub_cancel _ _

/-- The outward rather than inward step of an added pair. -/
def back (x o : I) (k : ℕ) (q : I → ℝ) : ℝ :=
  ∑ y, g.jump x y * tagged g q (Pi.single o k + Pi.single y 1) (Pi.single x (k+1))

theorem back_derivative (hq : 0 ≤ q) (x o : I) (k : ℕ) :
    HasDerivWithinAt (fun t => mass g x o k (Function.update q x t) * t)
      (((k : ℝ) + 1) * mass g x o k q + back g x o k q) (Set.Ici 0) (q x) := by
  have h := tagged_derivative g hq (Pi.single o k) (Pi.single x (k+1)) x
  rw [next_leg, Pi.single_eq_same, Nat.cast_add, Nat.cast_one, tagged_symm g q
    (Pi.single o k) (Pi.single x k)] at h
  have he (t : ℝ) (ht : 0 ≤ t) :
      mass g x o k (Function.update q x t) * t = tagged g (Function.update q x t)
        (Pi.single o k + Pi.single x 1) (Pi.single x (k+1)) := by
    rw [Pi.single_add, cancel g (update_nonneg hq x ht), Function.update_self, tagged_symm]
    rfl
  exact h.congr (fun _ ht => he _ ht) (he _ (hq x))

theorem flow_eq (hq : 0 ≤ q) (ho : x ≠ o) (k : ℕ) :
    q x * flow g x o k q = ((k : ℝ) + 1) * mass g x o (k+1) q + back g x o (k+1) q := by
  have hu := uniqueDiffOn_Ici (0:ℝ) (q x) (hq x)
  have h := ((mass_derivative g hq ho k).fun_mul (hasDerivAt_id' (q x)).hasDerivWithinAt).derivWithin hu
  rw [(back_derivative g hq x o (k+1)).derivWithin hu, Function.update_eq_self, Nat.cast_add,
    Nat.cast_one] at h
  linarith only [h]

/-- Delete the new negative leg first. Every positive partner is at x, so
the cost is at most its multiplicity times one two-point function. -/
theorem remove (hq : 0 ≤ q) (x o y : I) (k : ℕ) :
    tagged g q (Pi.single o k + Pi.single y 1) (Pi.single x (k+1)) ≤
      ((k : ℝ) + 1) * mass g x o k q * response g q y x := by
  have h := residual_extract g hq (Pi.single o k) (Pi.single x (k+1)) y
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _), Pi.single_eq_same, next_leg,
    Nat.cast_add, Nat.cast_one, residual_comm g q (Pi.single o k) (Pi.single x k)] at h
  · rw [tagged_eq, mass, tagged_eq]
    refine (mul_le_mul_of_nonneg_left h (vacuum_pos _ _).le).trans_eq ?_
    ring
  · intro z _ hz
    rw [Pi.single_eq_of_ne hz, Nat.cast_zero, zero_mul, zero_mul]

end Degree

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
