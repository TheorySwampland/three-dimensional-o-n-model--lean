module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Detector.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Inverse

/-! Use the finite detector as coordinates on the projective orbit. Its
linear part is the identity, so change of chart preserves the first jet
of the block dynamics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference MvPowerSeries Module
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Pattern A → MvPowerSeries ι ℝ}

open Reference.Action.Series (undo)

variable {G F v H : ι → MvPowerSeries ι ℝ}

private theorem flat_conjugate (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hg : ∀ i, constantCoeff (G i) = 0)
    (ha : ∀ i j, constantCoeff (pderiv j (G i)) = 0)
    (hv : ∀ i, constantCoeff (v i) = 0) (hl : ∀ i, subst (step G) (v i) = X i)
    (hs : ∀ i, step H i = subst v (subst (step F) (step G i))) (i j : ι) :
    constantCoeff (pderiv j (H i)) = 0 := by
  have hh : constantCoeff (step H i) = 0 := by
    rw [hs]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hv) hv
      (constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (step_zero hz))
        (step_zero hz) (step_zero hg i))
  have hm := first_subst hg ha _ hh j
  rw [hs i,undo (step_zero hg) hv hl,← hs i,first_subst hz hd _ (step_zero hg i),
    step,step,map_add,map_add,map_add,map_add,ha,add_zero] at hm
  exact (add_left_cancel (hm.symm.trans (add_zero _).symm))

variable [MeasurableSpace A] [MeasurableSingletonClass A] {c : ℕ} {K : Channel c A}
    {q : Letters A}

theorem detector [DecidableEq ι] [Nonempty A] (b : Basis ι ℝ E)
    (hp : Projective p) (hq : K.push q = q) (he : ∀ z, constantCoeff (p z) = frequency q z)
    (hc : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (h : ∀ u : ι → ℝ, (∀ z, ∑ j, u j * coeff (Finsupp.single j 1) (p z) = 0) → u = 0) :
    ∃ (D : Detector A E) (t : ι → ℝ) (v : ι → MvPowerSeries ι ℝ),
      (∀ i, constantCoeff (v i) = 0) ∧
      (∀ i j, coeff (Finsupp.single j 1) (v i) = if i = j then 1 else 0) ∧
      (∀ i, subst v (column b D _ p i - C (t i)) = X i) ∧
      (∀ i, subst (fun j => column b D _ p j - C (t j)) (v i) = X i) ∧
      Nonempty (Experiment K b D (subst v ∘ p) q) ∧
      (∀ i, column b D _ (subst v ∘ p) i = C (t i) + X i) ∧
      force K b D (subst v ∘ p) = subst v ∘ force K b D p ∧
      ∀ i, step (force K b D (subst v ∘ p)) i =
        subst v (subst (step F) (column b D _ p i - C (t i))) := by
  obtain ⟨D,hD⟩ := tangent_detector b hp h
  let t (i : ι) := constantCoeff (column b D _ p i)
  let G (i : ι) := column b D _ p i - C (t i) - X i
  have hg (i) : constantCoeff (G i) = 0 := by
    unfold G
    rw [map_sub,map_sub,constantCoeff_C,constantCoeff_X,sub_zero]
    exact sub_self _
  have ha (i j) : constantCoeff (pderiv j (G i)) = 0 := by
    unfold G
    rw [map_sub,map_sub,map_sub,pderiv_C,sub_zero,hD,sub_self]
  have hG : step G = fun i => column b D _ p i - C (t i) := by
    funext i
    rw [step]
    exact add_sub_cancel _ _
  obtain ⟨v,hv,hl,hr⟩ := inverse hg ha
  have hx (i) : column b D _ (subst v ∘ p) i = C (t i) + X i := by
    have hu := hr i
    rw [hG,subst_sub (hasSubst_of_constantCoeff_zero hv),subst_C] at hu
    let T : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ :=
      substAlgHom (hasSubst_of_constantCoeff_zero hv)
    rw [show subst v = ⇑T from funext fun _ => (substAlgHom_apply _ _).symm,← column_map,
      Function.comp_apply,substAlgHom_apply,sub_eq_iff_eq_add.mp hu,add_comm]
  let H := force K b D (subst v ∘ p)
  have hs (i) : step H i = subst v (subst (step F) (step G i)) := by
    rw [hG]
    exact conjugate hc hz hv hx i
  obtain ⟨hp',he',hc'⟩ := transfer hp he hc hz hv (step_zero hg) hl H hs
  have hh (i) := force_zero K b D _ q he' hq i
  have hd' := flat_conjugate hz hd hg ha hv hl hs
  have hr' := Projective.of_orbit hp' hq he' hc' hh hd' t hx
  refine ⟨D,t,v,hv,?_,?_,?_,⟨hr'⟩,hx,force_subst K b D p hv,conjugate hc hz hv hx⟩
  · intro i j
    have hu := first_subst hg ha _ (hv i) j
    rw [hl] at hu
    rw [first_read,← hu,← first_read,coeff_index_single_X]
    simp only [eq_comm]
  · rw [hG] at hr
    exact hr
  rw [hG] at hl
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
