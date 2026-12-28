module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Expand

/-! The coefficient convolution for a moving operator on a finite test expansion. -/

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

def augmented (u : E) (d : ι →₀ ℕ) : E :=
  (if d = 0 then u else 0) + vector b p d

theorem expansion_add (u : E) (N : ℕ) (x : ι → ℝ) :
    u + (trim p N).sum (b.equivFunL.symm x) =
      ∑ d ∈ indices ι N, mon d x • augmented b p u d := by
  rw [expansion]
  simp only [augmented,smul_add,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem 0 (mem_indices.mpr (by simp))]
  · simp [mon]
  intro d _ hd
  simp [hd]

theorem split {d : ι →₀ ℕ} {N : ℕ} (hd : d.degree ≤ N)
    (p : (ι →₀ ℕ) → MvPowerSeries ι ℝ) :
    coeff d (∑ e ∈ indices ι N, monomial e 1 * p e) =
      ∑ a ∈ antidiagonal d, coeff a.1 (p a.2) := by
  simp only [map_sum,coeff_monomial_mul,one_mul,← sum_filter]
  refine sum_nbij' (fun e => (d-e,e)) Prod.snd ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => mem_antidiagonal.mpr (tsub_add_cancel_of_le (mem_filter.mp h).2)
  · intro a ha
    have h : a.2 ≤ d := (le_add_self).trans_eq (mem_antidiagonal.mp ha)
    exact mem_filter.mpr ⟨mem_indices.mpr ((Finsupp.degree_mono h).trans hd),h⟩
  · exact fun _ _ => rfl
  · rintro ⟨e,f⟩ h
    have h' : e + f = d := mem_antidiagonal.mp h
    simp [← h']
  · exact fun _ _ => rfl

/-- A finite expansion of the vector input makes the output of a
moving linear map into a sum of scalar monomials. -/
theorem action {T : FormalMultilinearSeries ℝ X (E →L[ℝ] F)}
    {f : X → E →L[ℝ] F} {g : X → F} {r : FormalMultilinearSeries ℝ X F}
    (u : E) (hf : HasFPowerSeriesAt f T 0) (hg : HasFPowerSeriesAt g r 0)
    {N : ℕ} (he : ∀ x, g x = f x (u + (trim p N).sum x)) (L : F →L[ℝ] ℝ)
    {d : ι →₀ ℕ} (hd : d.degree ≤ N) :
    L (vector b r d) = ∑ a ∈ antidiagonal d,
      L (vector b T a.1 (augmented b p u a.2)) := by
  let J (e : ι →₀ ℕ) := L.comp (ContinuousLinearMap.apply ℝ F (augmented b p u e))
  let P (e : ι →₀ ℕ) := scalar b ((J e).compFormalMultilinearSeries T)
  have hJ (e : ι →₀ ℕ) : Realizes (P e) (fun x => J e (f (b.equivFunL.symm x))) := by
    obtain ⟨_,ht⟩ := hf
    exact realizes_scalar b ((J e).comp_hasFPowerSeriesOnBall ht).hasFPowerSeriesAt
  have hu : scalar b (L.compFormalMultilinearSeries r) =
      ∑ e ∈ indices ι N, monomial e 1 * P e := by
    obtain ⟨_,ht⟩ := hg
    refine (realizes_scalar b (L.comp_hasFPowerSeriesOnBall ht).hasFPowerSeriesAt).unique ?_
    change Realizes _ (fun x => L (g (b.equivFunL.symm x)))
    simp only [he,expansion_add,map_sum,map_smul,smul_eq_mul]
    exact Realizes.sum _ fun e _ => (realizes_mon e).mul (hJ e)
  rw [← vector_scalar,hu,split hd]
  exact sum_congr rfl fun a _ => vector_scalar b T (J a.2) a.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end
