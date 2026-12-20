module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Stabilizer

/-! The second moment under the stabilizer average in continuity/sphere.md,
lines 66–69 and 80. One row of an orthogonal transformation has squared
norm one. The fixed axis contributes zero to a transverse row. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

private theorem sum_sq_pole_apply (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (j : Fin N) :
    (∑ k, (U (pole k) j)^2) = 1 := by
  have he (k : Fin N) : U (pole k) j = U.symm (pole j) k := by
    rw [← inner_pole j,real_inner_comm,U.inner_map_eq_flip,inner_pole]
  have hn := EuclideanSpace.norm_sq_eq (U.symm (pole j))
  simp only [U.symm.norm_map,norm_pole,one_pow,Real.norm_eq_abs,sq_abs] at hn
  simpa only [he] using hn.symm

theorem fixedAverage_square (hij : i ≠ j) :
    fixedAverage i (fun x => (x j)^2) (pole j) = 1 / ((N.val : ℝ) - 1) := by
  let F := fun x : SpinSpace N => (x j)^2
  let A := fun k : Fin N => fixedAverage i F (pole k)
  have hc (k : Fin N) : Continuous (fun g : ↥(fixGroup i) => F (spinAction g.val (pole k))) :=
    ((EuclideanSpace.proj j).continuous.comp
      ((continuous_fixAction i).comp (continuous_id.prodMk continuous_const))).pow 2
  have hs : (∑ k, A k) = 1 := by
    unfold A fixedAverage
    rw [← integral_finsetSum _ (fun k _ =>
      (hc k).integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [F,sum_sq_pole_apply,integral_const,probReal_univ,one_smul]
  have hi (g : ↥(fixGroup i)) : spinAction g.val (pole i) = pole i := spinAction_fix g
  have hz : A i = 0 := by simp [A,fixedAverage,F,hi,pole_apply,hij.symm]
  have he (k : Fin N) : A k = A j - (if k = i then A j else 0) := by
    by_cases hk : k = i
    · simp [hk,hz]
    rw [ite_eq_right hk,sub_zero]
    obtain ⟨U,hu,hk'⟩ := exists_fix_pole hij.symm hk
    change fixedAverage i F (pole k) = _
    rw [← hk']
    exact fixedAverage_apply i F U hu (pole j)
  have ha : ((N.val : ℝ) - 1) * A j = 1 := by
    refine Eq.trans ?_ hs
    rw [Finset.sum_congr rfl (fun k _ => he k),Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ i),sub_mul,one_mul]
  exact (eq_div_iff (left_ne_zero_of_mul_eq_one ha)).mpr ((mul_comm _ _).trans ha)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
