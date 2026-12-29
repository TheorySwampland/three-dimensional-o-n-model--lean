module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing

/-! A chain with intermediate remainders resolves the ordinary product
by the position of its first complementary insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew

/-- The chain of length (n+1) has (n) intermediate remainders. -/
def marked {S : Type*} [Monoid S] (A R : S) (n : ℕ) : S := A * (R*A)^n

private theorem marked_step {S : Type*} [Ring S] (A R : S) (n : ℕ) :
    marked A R n * A = marked A R (n+1) + marked A R n * (1-R)*A := by
  simp only [marked,pow_succ]
  noncomm_ring

theorem recurrence_ring {S : Type*} [Ring S] (A R : S) (n : ℕ) :
    A^(n+1) = marked A R n +
      ∑ j ∈ Finset.range n, marked A R j * (1-R) * A^(n-j) := by
  induction n with
  | zero => simp [marked]
  | succ n ih =>
    have hsum : (∑ j ∈ Finset.range n, marked A R j * (1-R) * A^(n-j))*A =
        ∑ j ∈ Finset.range n, marked A R j * (1-R) * A^(n+1-j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : n+1-j = (n-j)+1 := by have := Finset.mem_range.mp hj; omega
      rw [hj',pow_succ,mul_assoc]
    rw [pow_succ,ih,add_mul,marked_step,hsum,Finset.sum_range_succ]
    have hlast : n.succ-n = 1 := by omega
    rw [hlast,pow_one]
    abel

variable {𝕜 X E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

def remainder (f : E →L[𝕜] X) (g : X →L[𝕜] E) (D : E →L[𝕜] E) : X →L[𝕜] X :=
  1 - f.comp (D.comp g)

theorem recurrence (A : X →L[𝕜] X) (f : E →L[𝕜] X) (g : X →L[𝕜] E)
    (D : E →L[𝕜] E) (n : ℕ) :
    A^(n+1) = marked A (remainder f g D) n +
      ∑ j ∈ Finset.range n, marked A (remainder f g D) j * (f.comp (D.comp g)) * A^(n-j) := by
  simpa only [remainder,sub_sub_cancel] using recurrence_ring A (remainder f g D) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew
end
