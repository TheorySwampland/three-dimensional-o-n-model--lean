module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Trim

/-! Coordinate conversion commutes with arbitrary formal composition at a zero constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution

open Filter Finset MvPowerSeries
open UniqueCFT.Rigidity.Approx
open scoped Topology

variable {ι : Type} [Fintype ι]
    {p q : MvPowerSeries ι ℝ} {f g : (ι → ℝ) → ℝ}

variable {σ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    {P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ}
    {Q : FormalMultilinearSeries ℝ (ι → ℝ) (σ → ℝ)}
    {Y : (ι → ℝ) → σ → ℝ} {N : ℕ}

open Path.Series (trim trim_eq trim_series composition_eq)

theorem taylor_trim (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (N : ℕ) :
    taylor (trim P N) = (truncTotal (N+1) (taylor P)).toMvPowerSeries := by
  ext d
  rw [MvPolynomial.coeff_coe,coeff_truncTotal_eq_ite]
  by_cases hd : d.degree ≤ N
  · rw [ite_eq_left (Nat.lt_succ_of_le hd)]
    simp only [coeff_taylor _ (d := d) rfl,trim_eq hd]
  rw [ite_eq_right (mt Nat.le_of_lt_succ hd)]
  simp only [coeff_taylor _ (d := d) rfl,trim,ite_eq_right hd,_root_.zero_apply,sum_const_zero]

omit [DecidableEq σ] in
theorem coordinate_trim (Q : FormalMultilinearSeries ℝ (ι → ℝ) (σ → ℝ)) (N : ℕ) (i : σ) :
    coordinate (trim Q N) i = (truncTotal (N+1) (coordinate Q i)).toMvPowerSeries := by
  rw [coordinate,coordinate,← taylor_trim]
  apply congrArg taylor
  funext n
  by_cases h : n ≤ N
  · simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,trim_eq h]
  simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,trim,ite_eq_right h]
  ext v
  simp

/-- Formal substitution does not require either series to converge.
For the coefficient of degree d, the two polynomials through d suffice. -/
theorem formal (P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ) (hz : Q 0 = 0) :
    taylor (P.comp Q) = subst (coordinate Q) (taylor P) := by
  ext d
  let N := d.degree
  have hd : d.degree < N+1 := Nat.lt_succ_self _
  have hh : ∀ n, N+1 ≤ n → trim P N n = 0 := fun n h => ite_eq_right (not_le.mpr h)
  have h₀ : trim Q N 0 = 0 := by rw [trim_eq (Nat.zero_le _),hz]
  have ht := polynomial hh (trim_series Q N) h₀
  have he : (trim P N).comp (trim Q N) d.degree = P.comp Q d.degree :=
    composition_eq (fun _ h => trim_eq h) (fun _ h => trim_eq h)
  calc
    _ = coeff d (taylor ((trim P N).comp (trim Q N))) := by
      simp only [coeff_taylor _ (d := d) rfl,he]
    _ = _ := by
      rw [ht,taylor_trim,← coeff_truncTotal _ hd,← coeff_truncTotal
        (subst (coordinate Q) (taylor P)) hd,truncTotal_subst (coordinate_zero hz)]
      simp only [funext (coordinate_trim Q N)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution
end
