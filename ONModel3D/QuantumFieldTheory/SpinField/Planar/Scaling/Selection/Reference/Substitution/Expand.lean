module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Vector

/-! Read an entire finite vector jet as a finite family of coordinate monomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution

open Module Finset MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor letter counts coeff_taylor level mem_level prod_counts Conv)
open Path.Series (trim trim_eq trim_series composition_eq)
open scoped Topology

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Basis ι ℝ X) (p : FormalMultilinearSeries ℝ X E)

def mon (d : ι →₀ ℕ) (x : ι → ℝ) : ℝ := ∏ i, x i ^ d i

omit [DecidableEq ι] in
theorem realizes_mon (d : ι →₀ ℕ) :
    Realizes (monomial d 1) (mon d) := by
  classical
  constructor
  · rw [map_monomial]
    exact Conv.monomial _ _
  filter_upwards with x
  rw [map_monomial,UniqueCFT.Rigidity.Approx.eval,tsum_eq_single d]
  · simp [mon,Complex.ofReal_prod]
  intro e he
  rw [coeff_monomial_ne he,zero_mul]

theorem ordered (n : ℕ) (x : ι → ℝ) :
    p n (fun _ => b.equivFunL.symm x) =
      ∑ w : Fin n → ι, (∏ i, x (w i)) •
        p n (b.equivFunL.symm.toContinuousLinearMap ∘ letter w) := by
  let e (j : ι) : ι → ℝ := Pi.single j 1
  have hx : (∑ j, x j • e j) = x := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  let A := p.compContinuousLinearMap b.equivFunL.symm.toContinuousLinearMap n
  have he := A.map_sum (α := fun _ => ι) (fun _ j => x j • e j)
  simp only [hx] at he
  refine he.trans (Finset.sum_congr rfl fun w _ => ?_)
  exact A.map_smul_univ (fun i => x (w i)) (fun i => e (w i))

theorem grouped (n : ℕ) (x : ι → ℝ) :
    p n (fun _ => b.equivFunL.symm x) =
      ∑ d ∈ level ι n, mon d x • vector b p d := by
  rw [ordered,← sum_fiberwise_of_maps_to (s := univ) (t := level ι n)
    (g := counts) (fun (w : Fin n → ι) _ => by simp)]
  refine sum_congr rfl fun d hd => ?_
  rw [vector_eq b p (mem_level.mp hd),Finset.smul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [mon,← (mem_filter.mp hw).2,prod_counts]

theorem expansion (N : ℕ) (x : ι → ℝ) :
    (trim p N).sum (b.equivFunL.symm x) =
      ∑ d ∈ indices ι N, mon d x • vector b p d := by
  have h₀ : ∀ n, N+1 ≤ n → trim p N n = 0 := fun _ h => ite_eq_right (not_le.mpr h)
  rw [FormalMultilinearSeries.sum_of_finite _ h₀,FormalMultilinearSeries.partialSum,indices,
    sum_biUnion]
  · refine sum_congr rfl fun n hn => ?_
    rw [trim_eq (Nat.le_of_lt_succ (mem_range.mp hn)),grouped]
  intro i _ j _ h
  exact disjoint_left.mpr fun d hi hj => h ((mem_level.mp hi).symm.trans (mem_level.mp hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end
