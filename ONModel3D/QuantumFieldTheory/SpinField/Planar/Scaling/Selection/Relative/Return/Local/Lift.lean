module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Inverse

/-! Lift the local frame of any chosen multiplicity, keeping the
independent variables of the detector. At most one ordinary inverse
is needed per local energy level. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Shift

open Center Reference.Action Reference.Action.Series MvPowerSeries Finset

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Fintype ι] [DecidableEq ι] [Module ℝ E] in
private theorem family (H : (σ → Series ι E) → σ → Series ι E)
    (hs : ∀ v w n, (∀ i, Same n (v i) (w i)) → ∀ j, Same (n+1) (H v j) (H w j)) :
    ∃ v, H v = v := by
  let u (V : Series ι (σ → E)) (j : σ) := ofFn fun d => term d V j
  let h := fun (V : Series ι (σ → E)) => ofFn fun d j => term d (H (u V) j)
  have hg (v w n) (hv : Same n v w) : Same (n+1) (h v) (h w) := by
    have he (i) : Same n (u v i) (u w i) := fun d hd => congrFun (hv d hd) i
    exact fun d hd => funext fun j => hs _ _ _ he j d hd
  obtain ⟨v,hv,_⟩ := Center.contract h hg
  exact ⟨u v,funext fun j => Series.ext fun d => congrFun (congrArg (term d) hv) j⟩

variable [Fintype σ] [DecidableEq σ]

theorem lift_level {P G : Module.End ℝ E} {U : σ → E} {J : σ → E →ₗ[ℝ] ℝ}
    {T : Module.End (MvPowerSeries ι ℝ) (Series ι E)}
    (h : Splits P U J G) (ht : ∀ x, term 0 (T x) = P (term 0 x)) :
    ∃ (V : σ → Series ι E) (L : Matrix σ σ (MvPowerSeries ι ℝ)),
      (∀ j, term 0 (V j) = U j) ∧
      (∀ i j, evaluate (J i) (V j) = if i = j then 1 else 0) ∧
      (∀ i j, constantCoeff (L i j) = 0) ∧
      ∀ j, T (V j) = V j + ∑ i, L i j • V i := by
  let R := T - linear P
  have hr (x) : term 0 (R x) = 0 := by
    rw [show R x = T x - linear P x from rfl,map_sub,ht,term_linear,sub_self]
  let r := fun (v : σ → Series ι E) j => R (v j) - ∑ i, evaluate (J i) (R (v j)) • v i
  let H := fun (v : σ → Series ι E) j => embed (U j) + linear G (r v j)
  have hs (v w : σ → Series ι E) (n) (hw : ∀ i, Same n (v i) (w i)) (j) :
      Same (n+1) (H v j) (H w j) := by
    apply (same_refl _ _).add
    apply Same.linear
    have he := gain hr (hw j)
    apply he.sub
    intro d hd
    rw [map_sum,map_sum]
    exact sum_congr rfl fun i _ => product (J i) (hr _) he (hw i) d hd
  obtain ⟨V,hV⟩ := family H hs
  have hv (j) : V j = embed (U j) + linear G (r V j) := (congrFun hV j).symm
  have hn (i j) : evaluate (J i) (V j) = if i = j then 1 else 0 := by
    have he : evaluate (J i) (linear G (r V j)) = 0 := by
      ext d
      rw [evaluate_coeff,term_linear,h.complement,map_zero]
    rw [hv j,map_add,he,add_zero,evaluate_embed,h.pin]
    split <;> simp
  have hz (i j) : evaluate (J i) (r V j) = 0 := by
    simp [r,evaluate_smul,hn,mul_ite]
  refine ⟨V,Matrix.of fun i j => evaluate (J i) (R (V j)),?_,hn,?_,?_⟩
  · intro j
    have h₀ : term 0 (r V j) = 0 := by
      simp only [r,map_sub,map_sum,term_smul,Finsupp.antidiagonal_zero,sum_singleton,
        evaluate_coeff,hr,map_zero,zero_smul,sum_const_zero,sub_zero]
    rw [hv j,map_add,initial,term_linear,h₀,map_zero,add_zero]
  · intro i j
    rw [Matrix.of_apply,← coeff_zero_eq_constantCoeff_apply,evaluate_coeff,hr,map_zero]
  · intro j
    have he : V j - linear P (V j) = r V j := by
      rw [hv j,map_add,linear_embed,h.fixed,add_sub_add_left_eq_sub]
      apply Series.ext
      intro d
      rw [map_sub,term_linear,term_linear,term_linear,h.inverse]
      have hf (i) : J i (term d (r V j)) = 0 := by
        rw [← evaluate_coeff,hz,map_zero]
      simp only [hf,zero_smul,sum_const_zero,sub_zero]
    have h₁ : V j + (∑ i, evaluate (J i) (R (V j)) • V i) =
        R (V j) + linear P (V j) := sub_eq_sub_iff_add_eq_add.mp he
    rw [show R (V j) = T (V j) - linear P (V j) from rfl,sub_add_cancel] at h₁
    exact h₁.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Shift
end
