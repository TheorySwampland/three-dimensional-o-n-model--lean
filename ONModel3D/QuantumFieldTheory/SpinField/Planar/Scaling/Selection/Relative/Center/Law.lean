module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Transport

/-! The Poisson equation for the ordinary posterior solves the
full reverse equation. The higher terms of the signed law vanish
on constants, as a consequence of the normalization of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries Module

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R D : Module.End ℝ E} {e : E} {q : Dual ℝ E}
    {F b : ι → MvPowerSeries ι ℝ} {A : (ι →₀ ℕ) → Module.End ℝ E}

structure Poisson (R D : Module.End ℝ E) (q : Dual ℝ E) (e : E) : Prop where
  normalized : q e = 1
  constant : R e = e
  invariant : ∀ x, q (R x) = q x
  zero : D e = 0
  inverse : ∀ x, D x - D (R x) = x - q x • e

structure Law (F : ι → MvPowerSeries ι ℝ) (A : (ι →₀ ℕ) → Module.End ℝ E)
    (q : Dual ℝ E) (e : E) (Q : Series ι (Dual ℝ E)) : Prop where
  initial : term 0 Q = q
  normalized : reading Q (embed e) = 1
  fixed : propagate F A Q = Q

theorem Poisson.law (h : Poisson (A 0) D q e)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (h₁ : ∀ d, d ≠ 0 → A d e = 0) : ∃ Q, Law F A q e Q := by
  let B := fun d => Dual.transpose (A d)
  let H := fun r : Series ι (Dual ℝ E) =>
    embed q + linear (Dual.transpose D) (higher F B r)
  have hk (r s : Series ι (Dual ℝ E)) (n) (hm : Same n r s) : Same (n+1) (H r) (H s) :=
    (same_refl _ _).add ((higher_gain hz hd B hm).linear _)
  obtain ⟨Q,hQ,_⟩ := contract H hk
  let U := higher F B Q
  have hi : term 0 Q = q := by
    have ht := congrArg (term 0) hQ.symm
    unfold H at ht
    rwa [map_add,initial,term_linear,higher_initial hz,map_zero,add_zero] at ht
  have he (d) (x : E) : term d Q x = term d (embed q) x + term d U (D x) := by
    have ht := congrArg (term d) hQ.symm
    unfold H at ht
    rw [map_add,term_linear] at ht
    exact DFunLike.congr_fun ht x
  have hq : reading Q (embed e) = 1 := by
    ext d
    rw [reading,value_embed,he,h.zero,map_zero,add_zero,term_embed,coeff_one]
    split
    · exact h.normalized
    rfl
  have hh (d) (x : E) : term d U x =
      term d (propagate F A Q) x - term d Q (A 0 x) := rfl
  have ht := propagate_one (step_zero hz) h.constant h₁ hq
  have hu (d) : term d U e = 0 := by
    have ht' := congrArg (coeff d) (ht.trans hq.symm)
    rw [reading,reading,value_embed,value_embed] at ht'
    rw [hh,h.constant,ht',sub_self]
  refine ⟨Q,hi,hq,Series.ext fun d => LinearMap.ext fun x => ?_⟩
  have hr : term d (embed q) (A 0 x) = term d (embed q) x := by
    rw [term_embed]
    split
    · exact h.invariant _
    rfl
  have hm : term d Q x - term d Q (A 0 x) = term d U x := by
    rw [he,he,hr,add_sub_add_left_eq_sub,← map_sub,h.inverse,map_sub,map_smul,hu,
      smul_zero,sub_zero]
  exact (sub_left_inj.mp (hm.trans (hh d x))).symm

theorem Law.reverse {Q : Series ι (Dual ℝ E)} (h : Law F A q e Q)
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst (step F) (b i) = X i)
    (x : E) : reading Q (embed x) = subst (step F) (reading Q (backward b A (embed x))) :=
  transported (step_zero hz) hb hab h.fixed x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
