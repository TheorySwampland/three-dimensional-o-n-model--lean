module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport.Gram
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-! A finite Gram expansion obtained by filling a positive tail with
the columns of its square root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix Finset Filter
open scoped MatrixOrder Topology

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem finite_feature_gram (G : Matrix I I ℝ) (c : ℕ × ℕ → ℝ)
    (f : ℕ × ℕ → I → ℝ) {C : ℝ}
    (hgram : ∀ i j, HasSum (fun k => ((c k)^2 • vecMulVec (f k) (f k)) i j) (G i j))
    (hf : ∀ k i, |f k i| ≤ 1) (hc : ∀ k, 0 ≤ c k) (hC : HasSum c C) :
    ∃ (L : Type) (_ : Fintype L) (a : L → ℝ) (u : L → I → ℝ),
      (∀ l, 0 ≤ a l) ∧ (∑ l, a l) ≤ C+1 ∧ (∀ l i, |u l i| ≤ 1) ∧
      G = ∑ l, (a l)^2 • vecMulVec (u l) (u l) := by
  classical
  let P (k : ℕ × ℕ) : Matrix I I ℝ := (c k)^2 • vecMulVec (f k) (f k)
  have hp (k) : 0 ≤ P k := by
    refine smul_nonneg (sq_nonneg _) (Matrix.nonneg_iff_posSemidef.mpr ?_)
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (f k)
  have hsum : HasSum P G := Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => hgram i j
  let ε : ℝ := 1 / (Fintype.card I + 1)
  have hε : 0 < ε := by positivity
  have htr : Continuous (Matrix.trace : Matrix I I ℝ → ℝ) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => continuous_apply_apply i i
  have hlim : Tendsto (fun s : Finset (ℕ × ℕ) => (G - ∑ k ∈ s, P k).trace) atTop (𝓝 0) := by
    have hlim' : Tendsto (fun s : Finset (ℕ × ℕ) => G - ∑ k ∈ s, P k) atTop (𝓝 (G-G)) :=
      tendsto_const_nhds.sub hsum
    simpa only [sub_self,trace_zero,Function.comp_def] using htr.continuousAt.tendsto.comp hlim'
  obtain ⟨s,hs⟩ := (hlim.eventually_lt_const (pow_pos hε 2)).exists
  let R := G - ∑ k ∈ s, P k
  have hR : 0 ≤ R := sub_nonneg.mpr (sum_le_hasSum s (fun k _ => hp k) hsum)
  let S := CFC.sqrt R
  have hS : S * Sᵀ = R := by
    rw [sqrt_symmetric,CFC.sqrt_mul_sqrt_self _ hR]
  have hentry (i j : I) : |S i j| ≤ ε := by
    apply (sq_le_sq₀ (abs_nonneg _) hε.le).mp
    rw [sq_abs]
    calc
      _ ≤ ∑ k, (S i k)^2 := single_le_sum (fun k _ => sq_nonneg (S i k)) (mem_univ j)
      _ = R i i := by rw [← hS,Matrix.mul_apply]; simp only [transpose_apply,pow_two]
      _ ≤ R.trace := single_le_sum (fun k _ => hR.posSemidef.diag_nonneg (i := k)) (mem_univ i)
      _ ≤ ε^2 := hs.le
  have htail : ∑ j : I, ε^2 • vecMulVec (fun i => S i j / ε) (fun i => S i j / ε) = R := by
    ext i k
    rw [← hS,Matrix.mul_apply,Matrix.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    simp only [transpose_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
    field_simp
  let a : (s ⊕ I) → ℝ := Sum.elim (fun k => c k) (fun _ => ε)
  let u : (s ⊕ I) → I → ℝ := Sum.elim (fun k => f k) (fun j i => S i j / ε)
  refine ⟨s ⊕ I,inferInstance,a,u,?_,?_,?_,?_⟩
  · intro l
    cases l with
    | inl k => exact hc k
    | inr j => exact hε.le
  · have hb : (Fintype.card I : ℝ) * ε ≤ 1 := by
      rw [mul_one_div,div_le_one (by positivity)]
      exact le_add_of_nonneg_right zero_le_one
    simp only [a,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    rw [Finset.sum_coe_sort s c]
    exact add_le_add (sum_le_hasSum s (fun k _ => hc k) hC) hb
  · intro l i
    cases l with
    | inl k => exact hf k i
    | inr j =>
        change |S i j / ε| ≤ 1
        rw [abs_div,abs_of_pos hε,div_le_one hε]
        exact hentry i j
  · simp only [a,u,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,htail]
    change G = (∑ k : s, P k) + R
    rw [Finset.sum_coe_sort s P]
    exact (add_sub_cancel _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
