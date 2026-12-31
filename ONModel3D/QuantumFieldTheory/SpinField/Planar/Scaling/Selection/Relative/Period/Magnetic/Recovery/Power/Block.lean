module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Series

/-! Passing to the tangent iteration repeats the same linear block
on the diagonal. The other block can be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power

open ContinuousLinearMap (inl inr fst snd)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {H : E × E →L[ℝ] E × E}

theorem double (ha : Summable fun k : ℕ => ‖A^k‖) :
    Summable fun k : ℕ => ‖A.prodMap A ^ k‖ := by
  have he (k : ℕ) (x : E × E) : (A.prodMap A ^ k) x = ((A^k) x.1,(A^k) x.2) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self,one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ' (A.prodMap A),pow_succ' A]
      exact congrArg (A.prodMap A) ih
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg (A.prodMap A ^ k)) (fun k => ?_) ha
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A^k)) fun x => ?_
  rw [he,Prod.norm_mk]
  refine max_le (((A^k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    (((A^k).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  · exact norm_fst_le _
  exact norm_snd_le _

theorem block (ha : Summable fun k : ℕ => ‖A^k‖)
    (hf : ∀ x y, (H (x,y)).1 = A x) (hs : ∀ y, (H (0,y)).2 = A y) :
    Summable fun k : ℕ => ‖H^k‖ := by
  let T := (inr ℝ E E).comp (fst ℝ E E)
  let D := (inl ℝ E E).comp ((snd ℝ E E).comp (H.comp ((inl ℝ E E).comp (fst ℝ E E))))
  have ht : T^2 = 0 := by rw [pow_two]; exact ContinuousLinearMap.ext fun _ => rfl
  refine triangular (D := D) (double ha) ht ?_ ?_
  · refine ContinuousLinearMap.ext fun x => ?_
    change (0,(H x).1) = H (0,x.1)
    exact Prod.ext ((hf 0 _).trans (map_zero _)).symm ((hf x.1 x.2).trans (hs x.1).symm)
  refine ContinuousLinearMap.ext fun x => ?_
  have he : H (0,x.2) + H (x.1,0) = H x := by
    rw [← map_add,Prod.mk_add_mk,zero_add,add_zero]
  change H x = (A x.1,A x.2) + (0,(H (x.1,0)).2)
  refine Prod.ext ?_ ?_
  · simpa only [Prod.fst_add,add_zero] using hf x.1 x.2
  simpa only [Prod.snd_add,hs] using (congrArg Prod.snd he.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power
end
