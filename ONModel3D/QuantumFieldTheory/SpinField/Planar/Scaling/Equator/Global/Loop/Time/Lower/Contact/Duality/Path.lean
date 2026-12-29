module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Path.Word

/-! The weighted common-label pairing of two open time paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open scoped Kronecker

namespace Path

private theorem common {P R J : Type} [Fintype P] [Fintype R] [DecidableEq R]
    (W : Matrix P P ℝ) (A B : P × R → Matrix J J ℂ) :
    crossPair (withIdle R W) A B =
      ∑ i : P, ∑ j : P, (W i j : ℂ) • (∑ z : R, tensor (A (i,z)) (B (j,z))) := by
  classical
  simp only [crossPair, Fintype.sum_prod_type, withIdle, Matrix.kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.smul_sum, tensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

private theorem sum_segments {A B C D E R : Type} [Semiring R]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (a : A → R) (b : B → R) (c : C → R) (d : D → R) (e : E → R) :
    (∑ z : A × B × C × D × E, a z.1 * (b z.2.1 * (c z.2.2.1 *
      (d z.2.2.2.1 * e z.2.2.2.2)))) =
    (∑ z, a z) * ((∑ z, b z) * ((∑ z, c z) * ((∑ z, d z) * (∑ z, e z)))) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable {I K P J : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq J]

private theorem joined (C D : I × K → Matrix J J ℂ) (V V' : ℕ → Matrix J J ℂ)
    {b k : ℕ} (e : P ≃ (Fin b → I)) (i j : P) :
    (∑ z : Rest I K b k,
      tensor (walk C D V (schedule I K b k e (i,z)))
        (walk C D V' (schedule I K b k e (j,z)))) =
    walk (fun _ : Unit => doubledCap C) (flagged D) (fun t => tensor (V t) (V' t))
      ((), stamps k (e i) (e j), ()) := by
  let T (t : ℕ) := tensor (V t) (V' t)
  let cap (r : I × K) := tensor (C r) (C r)
  let idle (r : I × K) := tensor (D r) (D r)
  let active (t : Fin b) (r : K) := tensor (D (e i t,r)) (D (e j t,r))
  let left (w : Fin k → I × K) := word idle T w
  let mid (w : Fin b → K) :=
    (List.ofFn (fun t : Fin b => T (k+t.val) * active t (w t))).prod
  let right (w : Fin k → I × K) := word idle (fun t => T (k+b+t)) w
  let tail (r : I × K) := T (k+b+k) * cap r
  have ht (z : Rest I K b k) :
      tensor (walk C D V (schedule I K b k e (i,z))) (walk C D V' (schedule I K b k e (j,z))) =
      cap z.1 * (left z.2.1 * (mid z.2.2.1 * (right z.2.2.2.1 * tail z.2.2.2.2))) := by
    simp only [walk_eq, schedule, flatten_apply, word_append, tensor_mul, word_tensor]
    simp only [word, mul_assoc, T, cap, idle, active, left, mid, right, tail]
  have hl : (∑ w, left w) = word (flagged D) T (fun _ : Fin k => none) := by
    simpa only [left, word, flagged, doubledCap, idle, tensor] using
      (sum_word (fun _ : Fin k => idle) T)
  have hm : (∑ w, mid w) =
      word (flagged D) (fun t => T (k+t)) (fun t : Fin b => some (e i t,e j t)) := by
    simpa only [mid, word, flagged, active, tensor] using
      (sum_word active (fun t => T (k+t)))
  have hr : (∑ w, right w) = word (flagged D) (fun t => T (k+b+t)) (fun _ : Fin k => none) := by
    simpa only [right, word, flagged, doubledCap, idle, tensor] using
      (sum_word (fun _ : Fin k => idle) (fun t => T (k+b+t)))
  have he : (∑ r, tail r) = T (k+b+k) * doubledCap C := by
    change (∑ r, T (k+b+k) * cap r) = T (k+b+k) * ∑ r, cap r
    rw [Matrix.mul_sum]
  calc
    _ = ∑ z : Rest I K b k,
         cap z.1 * (left z.2.1 * (mid z.2.2.1 * (right z.2.2.2.1 * tail z.2.2.2.2))) :=
      Finset.sum_congr rfl fun z _ => ht z
    _ = (∑ r, cap r) * ((∑ w, left w) * ((∑ w, mid w) * ((∑ w, right w) * ∑ r, tail r))) :=
      sum_segments cap left mid right tail
    _ = _ := by
      rw [hl, hm, hr, he]
      simp only [walk_eq, stamps, word_append, mul_assoc]
      rfl

end Path

/-- Pair two half paths at every idle cut, keeping the active histories weighted by `W`. -/
theorem crossWalk {I K P J : Type} [Fintype I] [Fintype K] [Fintype P] [Fintype J]
    [DecidableEq J] {b k : ℕ} [DecidableEq (Rest I K b k)] (W : Matrix P P ℝ)
    (C D : I × K → Matrix J J ℂ) (V V' : ℕ → Matrix J J ℂ) (e : P ≃ (Fin b → I)) :
    crossPair (withIdle (Rest I K b k) W) (fun z => walk C D V (schedule I K b k e z))
      (fun z => walk C D V' (schedule I K b k e z)) =
    ∑ i : P, ∑ j : P, (W i j : ℂ) • walk (fun _ : Unit => doubledCap C) (flagged D)
      (fun t => V t ⊗ₖ (V' t).map (starRingEnd ℂ)) ((), stamps k (e i) (e j), ()) := by
  rw [Path.common]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (Path.joined C D V V' e i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
