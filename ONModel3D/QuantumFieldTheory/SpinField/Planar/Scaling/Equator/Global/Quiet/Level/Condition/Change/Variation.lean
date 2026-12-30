module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change of measure for the entropy of a finite observation.
A joint log density gives an upper bound after paying the full relative
entropy. A conditional log density gives a lower bound on the increase
in entropy cost, under any law for which the cost is finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change

open MeasureTheory Equator.Window.Ramp.Dual

variable {ι Ω : Type} [MeasurableSpace Ω] {R : Agreement ι Ω}
    {A B : Finset ι} {P Q μ : Measure Ω} {f g v : Ω → ℝ}

structure Reweight (P Q : Measure Ω) (v : Ω → ℝ) : Prop where
  meas : Measurable v
  finite : Integrable v Q
  formula : ∀ F : Ω → ℝ, Measurable F →
    (∫ x, F x ∂Q) = ∫ x, F x * Real.exp (v x) ∂P

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]

theorem Reweight.bound (h : Reweight P Q v) (hf : Density R μ P A f) (hi : Integrable f Q)
    (u : Test Ω) (hu : Uses R A u.f) :
    u.value μ Q ≤ (∫ x, f x ∂Q) + ∫ x, v x ∂Q := by
  rw [← integral_add hi h.finite]
  refine upper u (hi.add h.finite) ?_
  rw [h.formula (fun x => Real.exp (u.f x - (f x + v x)))
    (u.meas.sub (hf.meas.add h.meas)).exp]
  simp only [← Real.exp_add,show ∀ x, u.f x - (f x + v x) + v x = u.f x - f x from
    fun x => by ring]
  rw [hf.formula (fun x => Real.exp (u.f x - f x)) (u.meas.sub hf.meas).exp
    (fun x y hxy => by simp only [hu x y hxy,hf.use x y hxy])]
  simp only [← Real.exp_add,sub_add_cancel]

theorem Reweight.bounded (h : Reweight P Q v) (hf : Density R μ P A f) (hi : Integrable f Q)
    (hb : B ⊆ A) : BddAbove (values R μ Q B) := by
  refine ⟨(∫ x, f x ∂Q) + ∫ x, v x ∂Q,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h.bound hf hi u (hu.mono hb)

omit [IsProbabilityMeasure Q] in
private theorem test [IsProbabilityMeasure P] (hf : Density R μ P A f) (hi : Integrable f Q)
    (h : BddAbove (values R μ Q A)) :
    (∫ x, f x ∂Q) ≤ cost R μ Q A := by
  have he := hf.formula (fun _ => 1) measurable_const (fun _ _ _ => rfl)
  simp only [integral_const,probReal_univ,one_smul,one_mul] at he
  have hp : 0 < ∫ x, Real.exp (f x) ∂μ := he ▸ zero_lt_one
  have hj : Integrable (fun x => Real.exp (f x)) μ := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hl := variational h hf.meas hf.use hi hj hp
  rwa [← he,Real.log_one,sub_zero] at hl

/-- Append the conditional likelihood of A given B to any test on B. -/
theorem conditional (hf : Density R μ P A f) (hg : Density R μ P B g)
    (hi : Integrable f Q) (hj : Integrable g Q) (hb : B ⊆ A)
    (h : BddAbove (values R μ Q A)) :
    cost R μ Q B + ((∫ x, f x ∂Q) - ∫ x, g x ∂Q) ≤ cost R μ Q A := by
  apply (le_sub_iff_add_le).mp
  apply cost_le
  intro u hu
  let F := fun x => u.f x - g x + f x
  have hm : Measurable F := (u.meas.sub hg.meas).add hf.meas
  have he : (∫ x, Real.exp (F x) ∂μ) = ∫ x, Real.exp (u.f x) ∂μ := by
    have ht : Uses R B (fun x => Real.exp (u.f x - g x)) :=
      fun x y hxy => by simp only [hu x y hxy,hg.use x y hxy]
    have hv := (hf.formula _ (u.meas.sub hg.meas).exp (ht.mono hb)).symm.trans
      (hg.formula _ (u.meas.sub hg.meas).exp ht)
    simpa only [F,Pi.sub_apply,← Real.exp_add,sub_add_cancel] using hv
  have hp : 0 < ∫ x, Real.exp (F x) ∂μ := he.trans_gt ((Real.exp_pos _).trans_le (u.lower μ))
  have hj' : Integrable (fun x => Real.exp (F x)) μ := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hr : Uses R A F := by
    intro x y hxy
    simp only [F,hu.mono hb x y hxy,hg.use.mono hb x y hxy,hf.use x y hxy]
  have hi' : Integrable (fun x => u.f x - g x) Q := (u.integrable Q).sub hj
  have hl := variational h hm hr (hi'.add hi) hj' hp
  rw [he] at hl
  unfold F at hl
  rw [integral_add hi' hi,integral_sub (u.integrable Q) hj] at hl
  unfold Test.value Test.logMean
  linarith only [hl]

/-- Pay for the change only once, on the larger observation. -/
theorem Reweight.difference [IsProbabilityMeasure P] (h : Reweight P Q v)
    (hf : Density R μ P A f) (hg : Density R μ P B g)
    (hi : Integrable f Q) (hj : Integrable g Q) (hb : B ⊆ A) :
    cost R μ Q A - cost R μ Q B ≤
      ((∫ x, f x ∂Q) - ∫ x, g x ∂Q) + ∫ x, v x ∂Q := by
  have h₁ := cost_le (h.bound hf hi)
  have h₂ := test hg hj (h.bounded hf hi hb)
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Change
end
