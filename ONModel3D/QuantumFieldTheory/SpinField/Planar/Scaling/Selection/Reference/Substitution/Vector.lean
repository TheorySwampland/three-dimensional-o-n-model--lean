module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Basis

/-! Coordinate coefficients with values in a real normed space. -/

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

/-- The actual vector coefficient, with all ordered words of a given
multiplicity. No symmetry of the formal multilinear maps is needed. -/
def vector (d : ι →₀ ℕ) : E :=
  ∑ w : Fin d.degree → ι with counts w = d,
    p d.degree (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)

theorem vector_eq {d : ι →₀ ℕ} {n : ℕ} (hd : d.degree = n) :
    vector b p d = ∑ w : Fin n → ι with counts w = d,
      p n (b.equivFunL.symm.toContinuousLinearMap ∘ letter w) := by
  subst n
  rfl

theorem vector_linear (L : E →L[ℝ] F) (d : ι →₀ ℕ) :
    vector b (L.compFormalMultilinearSeries p) d = L (vector b p d) := by
  simp only [vector,map_sum,ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem vector_scalar (L : E →L[ℝ] ℝ) (d : ι →₀ ℕ) :
    coeff d (scalar b (L.compFormalMultilinearSeries p)) = L (vector b p d) :=
  vector_linear b p L d

theorem vector_congr {q : FormalMultilinearSeries ℝ X E} {d : ι →₀ ℕ}
    (h : p d.degree = q d.degree) : vector b p d = vector b q d := by
  simp only [vector,h]

theorem vector_zero : vector b p 0 = p 0 0 := by
  rw [vector_eq b p (map_zero Finsupp.degree)]
  simp only [counts,univ_eq_empty,sum_empty,filter_true,Fintype.sum_unique]
  exact congrArg (p 0) (Subsingleton.elim _ _)

def indices (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) :=
  (range (N+1)).biUnion (level ι)

theorem mem_indices {d : ι →₀ ℕ} {N : ℕ} :
    d ∈ indices ι N ↔ d.degree ≤ N := by
  simp [indices]

theorem realizes_scalar {q : FormalMultilinearSeries ℝ X ℝ} {f : X → ℝ}
    (h : HasFPowerSeriesAt f q 0) :
    Realizes (scalar b q) (fun x => f (b.equivFunL.symm x)) := by
  have hf : HasFPowerSeriesAt f q (b.equivFunL.symm.toContinuousLinearMap 0) := by
    rwa [map_zero]
  exact realizes hf.compContinuousLinearMap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end
