module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Marker
public import UniqueCFT.Analysis.Rigidity.Gradient.Chain
public import UniqueCFT.Analysis.Rigidity.Approx.Complete

/-! Differentiate the one-step change of coordinates before imposing
the stationary equations. The change acts as the identity on every
finite stationary algebra, including its nilpotent directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open MvPowerSeries IsLocalRing
open UniqueCFT.Rigidity.Arc (QuotientRing complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing
open UniqueCFT.Rigidity.Approx (maximal_variables)

variable {ι : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℝ}

def step (F : ι → MvPowerSeries ι ℝ) (i : ι) : MvPowerSeries ι ℝ := X i + F i

omit [Fintype ι] in
theorem step_zero (hz : ∀ i, constantCoeff (F i) = 0) (i : ι) :
    constantCoeff (step F i) = 0 := by
  rw [step,map_add,constantCoeff_X,hz,add_zero]

private theorem change_mem (hz : ∀ i, constantCoeff (F i) = 0)
    (M n : ℕ) (p : MvPowerSeries ι ℝ) :
    read F M (subst (step F) p) - read F M p ∈
      RingHom.ker (residue F M hz).toRingHom ^ n := by
  let J : Ideal (QuotientRing ι F M) := RingHom.ker (residue F M hz).toRingHom
  change _ ∈ J ^ n
  induction n generalizing p with
  | zero => rw [pow_zero J,Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have hm : p - C (constantCoeff p) ∈ Ideal.span (Set.range X) := by
      rw [← maximal_variables,maximal_series,map_sub,constantCoeff_C,sub_self]
    obtain ⟨q,hq⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
    change (∑ i, q i * X i) = p - C (constantCoeff p) at hq
    have h := hasSubst_of_constantCoeff_zero (step_zero hz)
    let T : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ := substAlgHom h
    have ht (i : ι) : read F M (T (X i)) = read F M (X i) := by
      rw [show T (X i) = step F i from substAlgHom_X h i,step,map_add,read_kill,add_zero]
    have hc : T (C (constantCoeff p)) = C (constantCoeff p) := T.commutes _
    have he : read F M (T p) - read F M p =
        ∑ i, (read F M (T (q i)) - read F M (q i)) * read F M (X i) := by
      have hp : p = (∑ i, q i * X i) + C (constantCoeff p) := by rw [hq,sub_add_cancel]
      conv_lhs => rw [hp]
      simp only [map_add,map_sum,map_mul,ht,hc,sub_mul,Finset.sum_sub_distrib,add_sub_add_right_eq_sub]
    rw [← substAlgHom_apply h,he,pow_succ J n]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [show T (q i) = subst (step F) (q i) from substAlgHom_apply h _]
    refine Ideal.mul_mem_mul (ih (q i)) ?_
    change residue F M hz (read F M (X i)) = 0
    exact constantCoeff_X _

theorem read_step (hz : ∀ i, constantCoeff (F i) = 0)
    (M : ℕ) (p : MvPowerSeries ι ℝ) : read F M (subst (step F) p) = read F M p := by
  have h := change_mem hz M (M+1) p
  rwa [residue_nil,Ideal.mem_bot,sub_eq_zero] at h

private theorem real_chain (hz : ∀ i, constantCoeff (F i) = 0)
    (j : ι) (p : MvPowerSeries ι ℝ) :
    pderiv j (subst (step F) p) =
      ∑ i, subst (step F) (pderiv i p) * pderiv j (step F i) := by
  have hx (i : ι) : constantCoeff (complexSeries ι (step F i)) = 0 := by
    rw [UniqueCFT.Rigidity.Arc.complexSeries_constant,step_zero hz,Complex.ofReal_zero]
  have hc (p : MvPowerSeries ι ℝ) :
      complexSeries ι (subst (step F) p) =
        subst (fun i => complexSeries ι (step F i)) (complexSeries ι p) :=
    map_subst (hasSubst_of_constantCoeff_zero (step_zero hz)) (h := algebraMap ℝ ℂ) p
  have hinj : Function.Injective (complexSeries ι) := by
    intro x y h
    ext d
    apply Complex.ofReal_injective
    exact congrArg (coeff d) h
  apply hinj
  rw [← complexSeries_pderiv,hc,UniqueCFT.Rigidity.Gradient.pderiv_subst hx,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hc,complexSeries_pderiv,complexSeries_pderiv]

theorem read_derivative (hz : ∀ i, constantCoeff (F i) = 0)
    (M : ℕ) (j : ι) (p : MvPowerSeries ι ℝ) :
    read F M (pderiv j (subst (step F) p)) - read F M (pderiv j p) =
      ∑ i, read F M (pderiv j (F i)) * read F M (pderiv i p) := by
  rw [real_chain hz,map_sum]
  simp only [map_mul,read_step hz,step,map_add,mul_add,Finset.sum_add_distrib]
  have he : (∑ i, read F M (pderiv i p) * read F M (pderiv j (X i))) =
      read F M (pderiv j p) := by
    rw [Finset.sum_eq_single j,pderiv_X_self,map_one,mul_one]
    · intro i _ hij
      rw [pderiv_X_of_ne hij,map_zero,mul_zero]
    simp
  rw [he,add_sub_cancel_left]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
