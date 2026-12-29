module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Detector.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Reverse.Leading

/-! In normalized coordinates the actual detector difference is the
conjugate displacement. Pulling it back recovers the original probability
orbit and preserves the flatness of its displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference MvPowerSeries Module
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Pattern A → MvPowerSeries ι ℝ}

variable {v F : ι → MvPowerSeries ι ℝ}

private theorem origin_subst (hv : ∀ i, constantCoeff (v i) = 0) (f : MvPowerSeries ι ℝ) :
    constantCoeff (subst v f) = constantCoeff f := by
  have he := hasSubst_of_constantCoeff_zero hv
  have h := constantCoeff_subst_eq_zero he hv (show constantCoeff (f - C (constantCoeff f)) = 0 by
    rw [map_sub,constantCoeff_C,sub_self])
  rwa [subst_sub he,subst_C,map_sub,constantCoeff_C,sub_eq_zero] at h

theorem first_subst (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (f : MvPowerSeries ι ℝ) (hf : constantCoeff f = 0) (j : ι) :
    constantCoeff (pderiv j (subst (step F) f)) = constantCoeff (pderiv j f) := by
  rw [← first_read,← first_read]
  refine Reverse.leading hz hd _ _ ?_
  intro e he
  rw [Finsupp.degree_single] at he
  rw [(Finsupp.degree_eq_zero_iff e).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he)),
    coeff_zero_eq_constantCoeff_apply,hf]

variable [MeasurableSpace A] [MeasurableSingletonClass A] {c : ℕ} {K : Channel c A}
    {q : Letters A} {G : ι → MvPowerSeries ι ℝ} {b : Basis ι ℝ E} {D : Detector A E}
    {t : ι → ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem force_subst (K : Channel c A) (b : Basis ι ℝ E) (D : Detector A E)
    (p : Pattern A → MvPowerSeries ι ℝ) (hv : ∀ i, constantCoeff (v i) = 0) :
    force K b D (subst v ∘ p) = subst v ∘ force K b D p := by
  let T : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ := substAlgHom (hasSubst_of_constantCoeff_zero hv)
  have ht : subst v = ⇑T := funext fun _ => (substAlgHom_apply _ _).symm
  rw [ht]
  funext i
  rw [force,force,Function.comp_apply,Pi.sub_apply,Pi.sub_apply,map_sub,← update_map,
    ← column_map,← column_map]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem conjugate (hc : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0)
    (hx : ∀ i, column b D _ (subst v ∘ p) i = C (t i) + X i) (i : ι) :
    step (force K b D (subst v ∘ p)) i =
      subst v (subst (step F) (column b D _ p i - C (t i))) := by
  let T : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ := substAlgHom (hasSubst_of_constantCoeff_zero hv)
  let U : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ := substAlgHom (hasSubst_of_constantCoeff_zero (step_zero hz))
  have hu : update K _ p = U ∘ p := funext fun z =>
    (hc z).trans (substAlgHom_apply (hasSubst_of_constantCoeff_zero (step_zero hz)) _).symm
  have ht : subst v = ⇑T := funext fun _ => (substAlgHom_apply _ _).symm
  have hs : subst (step F) = ⇑U := funext fun _ => (substAlgHom_apply _ _).symm
  rw [ht] at hx
  rw [ht,hs,step,force,Pi.sub_apply,← update_map,hu,← column_map,Function.comp_apply,
    ← column_map,Function.comp_apply,
    map_sub,map_sub,show U (C (t i)) = C (t i) from U.commutes _,
    show T (C (t i)) = C (t i) from T.commutes _]
  rw [hx,← sub_sub,add_sub_cancel]

omit [MeasurableSingletonClass A] in
theorem transfer (hp : Projective p) (he : ∀ z, constantCoeff (p z) = frequency q z)
    (hc : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (hg : ∀ i, constantCoeff (G i) = 0)
    (hl : ∀ i, subst G (v i) = X i)
    (H : ι → MvPowerSeries ι ℝ) (hs : ∀ i, step H i = subst v (subst (step F) (G i))) :
    Projective (subst v ∘ p) ∧ (∀ z, constantCoeff ((subst v ∘ p) z) = frequency q z) ∧
    Carries K (subst v ∘ p) H := by
  have ha := hasSubst_of_constantCoeff_zero hv
  have hb := hasSubst_of_constantCoeff_zero (step_zero hz)
  let T : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ := substAlgHom ha
  have ht : subst v = ⇑T := funext fun _ => (substAlgHom_apply _ _).symm
  refine ⟨?_,fun z => (origin_subst hv (p z)).trans (he z),?_⟩
  · intro s u h x
    rw [ht]
    simpa only [map_sum,Function.comp_apply] using congrArg T (hp h x)
  intro z
  have hH (i) : constantCoeff (step H i) = 0 := by
    rw [hs,origin_subst hv,origin_subst (step_zero hz),hg]
  have h₁ (i) : subst (step H) (v i) = subst v (step F i) := by
    rw [funext hs,← subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero (show ∀ j, constantCoeff (subst (step F) (G j)) = 0
        from fun j => (origin_subst (step_zero hz) _).trans (hg j))) ha,
      ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg) hb,hl,subst_X hb]
  rw [ht,← update_map,Function.comp_apply,Function.comp_apply,hc,← ht,subst_comp_subst_apply ha
    (hasSubst_of_constantCoeff_zero hH),funext h₁]
  exact subst_comp_subst_apply hb ha _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
