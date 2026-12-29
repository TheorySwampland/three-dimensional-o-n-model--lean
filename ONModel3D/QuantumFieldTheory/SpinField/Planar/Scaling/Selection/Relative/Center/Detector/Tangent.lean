module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior.Build

/-! Projectivity makes zero tangent readings persist under restriction.
One finite detector therefore recovers the whole tangent vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference MvPowerSeries Module
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Pattern A → MvPowerSeries ι ℝ}

variable (b : Basis ι ℝ E)

private def marginalMap (p : Pattern A → MvPowerSeries ι ℝ) (s : Finset Site) :
    E →ₗ[ℝ] ((↥s → A) → ℝ) :=
  LinearMap.pi fun y => ∑ j, coeff (Finsupp.single j 1) (p ⟨s,y⟩) • b.coord j

omit [Fintype A] in
private theorem marginalMap_apply (p : Pattern A → MvPowerSeries ι ℝ) (s : Finset Site)
    (x : E) (y : ↥s → A) :
    marginalMap b p s x y = ∑ j, coeff (Finsupp.single j 1) (p ⟨s,y⟩) * b.repr x j := by
  simp only [marginalMap,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Basis.coord_apply]

private def tangentRead (hp : Projective p) : Meet.Detection.Cylinders A E := by
  letI := Module.Finite.of_basis b
  refine ⟨fun s => (marginalMap b p s).toContinuousLinearMap,?_⟩
  intro s t h x hx
  change marginalMap b p t x = 0 at hx
  funext y
  change marginalMap b p s x y = 0
  rw [marginalMap_apply,← hp h y]
  simp only [map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun v _ =>
    (marginalMap_apply b p t x v).symm.trans (congrFun hx v)

theorem tangent_detector (hp : Projective p)
    (h : ∀ u : ι → ℝ, (∀ z, ∑ j, u j * coeff (Finsupp.single j 1) (p z) = 0) → u = 0) :
    ∃ D : Detector A E, ∀ i j, constantCoeff (pderiv j (column b D _ p i)) =
      constantCoeff (pderiv j (X i : MvPowerSeries ι ℝ)) := by
  let := Module.Finite.of_basis b
  let R := tangentRead b hp
  have hs (x : E) (hx : ∀ s, R.read s ((ContinuousLinearMap.id ℝ E) x) = 0) : x = 0 := by
    apply b.repr.injective
    ext i
    rw [map_zero]
    apply congrFun (h (fun j => b.repr x j) ?_) i
    rintro ⟨s,y⟩
    have hv : marginalMap b p s x y = 0 := congrFun (hx s) y
    rw [marginalMap_apply] at hv
    simpa only [mul_comm] using hv
  obtain ⟨D,hD⟩ := R.detector _ hs
  refine ⟨D,fun i j => ?_⟩
  have he := hD (b j)
  rw [Meet.Detection.Cylinders.operator_apply] at he
  have hu := congrArg (b.coord i) he
  change b.coord i (∑ y, marginalMap b p D.sites (b j) y • D.test y) = _ at hu
  simp only [marginalMap_apply,Basis.repr_self,Finsupp.single_apply,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,map_sum,map_smul,smul_eq_mul,
    Basis.coord_apply] at hu
  rw [column_variation,column_apply,map_sum]
  simp only [variation,map_mul]
  simp only [← first_read,MvPowerSeries.algebraMap_apply,constantCoeff_C]
  by_cases hi : i = j
  · subst i
    rw [first_read,pderiv_X_self,map_one]
    simpa using hu
  rw [first_read,pderiv_X_of_ne hi,map_zero]
  simpa [Ne.symm hi] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
