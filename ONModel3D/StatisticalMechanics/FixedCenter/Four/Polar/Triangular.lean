module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Prefix

/-! Two triangular changes of variables. Splitting off the
first index leaves a translated sum or product on the remaining indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

private theorem preserving_step {X : Type} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] (F : (Fin (m+1) → X) → Fin (m+1) → X)
    {g : X → X} {G : X → (Fin m → X) → Fin m → X} (hg : MeasurePreserving g μ μ)
    (hc : Measurable (Function.uncurry G))
    (hG : ∀ a, MeasurePreserving (G a) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ))
    (hh : ∀ x, F x 0 = g (x 0))
    (ht : ∀ x j, F x j.succ = G (x 0) (fun i => x i.succ) j) :
    MeasurePreserving F (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0
  have he : MeasurePreserving e (Measure.pi fun _ => μ)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) _
  let A (p : X × (Fin m → X)) := (g p.1, G p.1 p.2)
  have ha : MeasurePreserving A (μ.prod (Measure.pi fun _ => μ))
      (μ.prod (Measure.pi fun _ => μ)) :=
    hg.skew_product hc (.of_forall fun a => (hG a).map_eq)
  have hf : F = e.symm ∘ A ∘ e := by
    funext x
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    change (F x 0, fun i => F x (Fin.succAbove 0 i)) =
      (g (x 0), G (x 0) (fun i => x (Fin.succAbove 0 i)))
    simp only [Fin.zero_succAbove, hh, ht]
  rw [hf]
  exact (he.symm _).comp (ha.comp he)

private def sumFrom (a : ℂ) (W : Fin m → ℂ) (j : Fin m) : ℂ :=
  a + ∑ i : Fin m with i ≤ j, W i

private theorem sumFrom_preserving (m : ℕ) (a : ℂ) :
    MeasurePreserving (sumFrom (m := m) a) (Measure.pi fun _ => volume)
      (Measure.pi fun _ => volume) := by
  induction m generalizing a with
  | zero =>
    rw [show sumFrom (m:=0) a = id from Subsingleton.elim _ _]
    exact MeasurePreserving.id _
  | succ m ih =>
    refine preserving_step _ (G := fun x => sumFrom (m := m) (a + x))
      (measurePreserving_add_left volume a) ?_ (fun x => ih _) ?_ ?_
    · unfold Function.uncurry sumFrom
      fun_prop
    · intro x
      simp [sumFrom, sum_filter]
    · intro x j
      simp [sumFrom, sum_filter, Fin.sum_univ_succ, Fin.succ_le_succ_iff, add_assoc]

theorem accum_preserving (m : ℕ) : MeasurePreserving (accum (m := m)) volume volume :=
  sumFrom_preserving m 1

private def prodFrom (a : Circle) (ω : Fin m → Circle) (j : Fin m) : Circle :=
  a * ∏ i : Fin m with i ≤ j, ω i

private theorem prodFrom_preserving (m : ℕ) (a : Circle) :
    MeasurePreserving (prodFrom (m := m) a) (Measure.pi fun _ => XY.uniform)
      (Measure.pi fun _ => XY.uniform) := by
  induction m generalizing a with
  | zero =>
    rw [show prodFrom (m:=0) a = id from Subsingleton.elim _ _]
    exact MeasurePreserving.id _
  | succ m ih =>
    refine preserving_step _ (G := fun x => prodFrom (m := m) (a * x))
      (measurePreserving_mul_left XY.uniform a) ?_ (fun x => ih _) ?_ ?_
    · unfold Function.uncurry prodFrom
      fun_prop
    · intro x
      simp [prodFrom, prod_filter]
    · intro x j
      simp [prodFrom, prod_filter, Fin.prod_univ_succ, Fin.succ_le_succ_iff, mul_assoc]

theorem phase_preserving (m : ℕ) :
    MeasurePreserving phase (XY.product (Fin m)) (XY.product (Fin m)) := by
  have he : phase (m := m) = prodFrom 1 := by funext x j; simp [phase, prodFrom]
  rw [he]
  exact prodFrom_preserving _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
