module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Cluster

/-! Split a mixed word into crossing cumulants and a product of mixed
words on nonempty residual groups. The count of magnetic legs is
unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics (shift)

variable {I : Type} [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K : ℕ} {x : I → LatticeBond} {z : I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2}
  {g : I → I} {p : Choice I}

omit [Fintype I] [DecidablePred q] in
theorem consumed (h : Valid g q K p) : ∀ i ∈ p.1, q i := by
  intro i hi
  obtain ⟨A,hA,hi⟩ := p.2.exists_mem hi
  exact (h _ hA).1 i hi

theorem legs_sum (h : Valid g q K p) (flag : Bool) :
    ∑ A ∈ leftover g p.1, legs q flag A = legs q flag univ := by
  have he : ∑ A ∈ (complete g p).parts, legs q flag A = legs q flag univ := by
    unfold legs
    conv_rhs => rw [← (complete g p).biUnion_parts,
      sum_biUnion (complete g p).supIndep.pairwiseDisjoint]
    rfl
  rw [complete_parts,sum_union (disjoint_leftover g p),
    sum_eq_zero (fun A hA => legs_zero.mpr (h A hA).1),zero_add] at he
  exact he

omit [DecidablePred q] in
theorem no_rest (h : Valid g q K p) (he : ¬(leftover g p.1).Nonempty) :
    ∀ i ∈ (univ : Finset I), q i := by
  intro i _
  apply consumed h i
  by_contra hn
  have hi : i ∈ Cumulant.residual g p.1 (g i) := mem_residual.mpr ⟨hn,rfl⟩
  exact he ⟨_,mem_leftover.mpr ⟨ne_empty_iff_nonempty.mpr ⟨i,hi⟩,g i,rfl⟩⟩

private theorem grouped (h : Valid g q K p) (σ : SpinConfiguration 2) :
    (∏ A ∈ leftover g p.1, cluster ν T M R K x q flag j A σ) =
      (∏ l, corrected ν T M R K x ((Cumulant.residual g p.1 l).filter q) σ) *
      (∏ i, if q i then 1 else leg ν R flag j (x i) σ) := by
  rw [over_groups g p.1 (fun A => cluster ν T M R K x q flag j A σ) (cluster_empty _)]
  simp only [cluster,prod_mul_distrib,Cumulant.residual,prod_fiberwise]
  exact congrArg (_ * ·) (prod_subset (subset_univ p.1ᶜ)
    (fun i _ hi => ite_eq_left (consumed h i (notMem_compl.mp hi))))

def piece (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (x : I → LatticeBond) (q : I → Prop) [DecidablePred q] (flag : Bool)
    (j : Fin 2) (z : I) (g : I → I) (s : Finset I) : Observable :=
  fun σ => ∏ A ∈ leftover g s, body ν T M R K x q flag j A z σ

def coeff (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R : ℕ)
    (x : I → LatticeBond) (p : Choice I) : ℝ := ∏ A ∈ p.2.parts, -block ν T M R x A

theorem expansion (g : I → I) (σ : SpinConfiguration 2) :
    body ν T M R K x q flag j univ z σ =
      ∑ p ∈ choices g q K, coeff ν T M R x p * piece ν T M R K x q flag j z g p.1 σ := by
  let τ := shift (-(x z).1) σ
  have he := expand (block ν T M R x) (fun i => if q i then thermal ν T M R (x i) τ else 1)
    g q K
  simp_rw [wick_restrict] at he
  change corrected ν T M R K x (univ.filter q) τ *
    (∏ i, if q i then 1 else leg ν R flag j (x i) τ) = _
  have e : corrected ν T M R K x (univ.filter q) τ =
      ∑ p ∈ choices g q K, coeff ν T M R x p *
        ∏ l, corrected ν T M R K x ((Cumulant.residual g p.1 l).filter q) τ := he
  rw [e,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_assoc,← grouped (ν := ν) (T := T) (M := M) (R := R)
    (flag := flag) (j := j) (mem_choices.mp hp) τ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
