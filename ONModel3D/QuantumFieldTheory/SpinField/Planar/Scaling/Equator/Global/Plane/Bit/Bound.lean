module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bit.Pair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The entropy of one binary digit is bounded in every ambient
region by the cost of exchanging the two branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy Matrix

def index (i : Bit) : UniqueCFT.Entropy.Pattern {i} ≃ Fin 2 where
  toFun f := if f ⟨i,Finset.mem_singleton_self _⟩ then 1 else 0
  invFun n := value i (decide (n = 1))
  left_inv f := by
    funext a
    have ha : a = ⟨i,Finset.mem_singleton_self _⟩ := Subsingleton.elim _ _
    rw [ha]
    change decide ((if f ⟨i,Finset.mem_singleton_self _⟩ then 1 else 0 : Fin 2) = 1) =
      f ⟨i,Finset.mem_singleton_self _⟩
    cases f ⟨i,Finset.mem_singleton_self _⟩ <;> rfl
  right_inv n := by fin_cases n <;> rfl

variable {d : ℝ} {μ : ProbabilityMeasure (Bit → Bool)} {i : Bit}

theorem Pair.finite (h : Pair μ i d) (hd : 0 ≤ d) (U : Finset Bit) :
    finiteEntropy μ U {i} ≤ 4*d := by
  let T := U \ {i}
  let A := Matrix.reindex (index i) (index i) (reduction μ {i} T)
  have hp : A.PosSemidef := (reduction_posSemidef μ {i} T).submatrix (index i).symm
  have ht : A.trace = 1 := by unfold A; rw [trace_reindex,reduction_trace]
  have hf : UniqueCFT.Entropy.entropy A ≤ 4*d := by
    apply matrix hp ht hd
    have hh : A 0 0 + A 1 1 - 2*A 0 1 ≤ d^2 * (A 0 0 + A 1 1) :=
      h.overlap (U := T) (by simp [T])
    have he : A 0 0 + A 1 1 = 1 := by
      simpa only [trace,Fin.sum_univ_two,diag_apply] using ht
    have hx : A 1 0 = A 0 1 := by
      simpa only [conjTranspose_apply,star_trivial] using
        congrArg (fun B : Matrix (Fin 2) (Fin 2) ℝ => B 0 1) hp.isHermitian.eq
    rw [he,mul_one] at hh
    rw [det_fin_two,hx]
    linarith only [hh,congrArg (fun x : ℝ => x^2) he,sq_nonneg (A 0 0-A 1 1),
      sq_nonneg (1/2-A 0 1),sq_nonneg d]
  simpa only [A,entropy_reindex,T,finiteEntropy] using hf

theorem Pair.region (h : Pair μ i d) (hd : 0 ≤ d) :
    regionEntropy μ {i} ≤ 4*d :=
  le_of_tendsto (tendsto_finiteEntropy μ {i}) (.of_forall (h.finite hd))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bit
end
