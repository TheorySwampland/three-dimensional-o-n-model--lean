module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Definition

/-! Refreshing all entries of a finite block simultaneously.
Logarithmic averaging removes precisely these labels. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling

open MeasureTheory Finset
open Scaling.Equator.Window.Ramp.Dual

variable {ι Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {R : Agreement ι Ω} {P : Measure Ω} {A B : Finset ι}

structure Refresh (R : Agreement ι Ω) (P : Measure Ω) (B : Finset ι)
    (X : Type) [MeasurableSpace X] where
  ρ : ProbabilityMeasure X
  put : Ω × X → Ω
  fresh : MeasurePreserving put (P.prod ρ.toMeasure) P
  fixed : ∀ x z j, j ∉ B → R j (put (x,z)) x
  matchAt : ∀ x y z j, j ∈ B ∨ R j x y → R j (put (x,z)) (put (y,z))

namespace Refresh

variable (w : Refresh R P B X) (u v : Test Ω)

/-- The log of the conditional integral of the exponential test. -/
def averaged : Test Ω where
  f x := Real.log (∫ z, Real.exp (u.f (w.put (x, z))) ∂w.ρ.toMeasure)
  meas := (((u.meas.comp w.fresh.measurable).exp.stronglyMeasurable.integral_prod_right'
    (ν := w.ρ.toMeasure)).measurable).log
  K := u.K
  bound x := (u.pull (fun z => w.put (x, z))
    (w.fresh.measurable.comp (measurable_const.prodMk measurable_id))).mean_bound w.ρ.toMeasure

theorem exponential (x : Ω) : Real.exp ((w.averaged u).f x) =
    ∫ z, Real.exp (u.f (w.put (x, z))) ∂w.ρ.toMeasure :=
  (u.pull (fun z => w.put (x, z))
    (w.fresh.measurable.comp (measurable_const.prodMk measurable_id))).exp_mean w.ρ.toMeasure


theorem uses [DecidableEq ι] {u : Test Ω} (h : Uses R (A ∪ B) u.f) : Uses R A (w.averaged u).f := by
  intro x y he
  apply Real.exp_injective
  rw [w.exponential, w.exponential]
  refine integral_congr_ae (ae_of_all _ fun z => congrArg Real.exp (h _ _ ?_))
  intro j hj
  exact w.matchAt _ _ _ _ ((mem_union.mp hj).symm.imp_right (he j))

theorem unchanged [DecidableEq ι] {f : Ω → ℝ} (h : Uses R A f) (hi : Disjoint A B) (x : Ω) (z : X) :
    f (w.put (x, z)) = f x :=
  h _ _ (fun j hj => w.fixed x z j (disjoint_left.mp hi hj))

theorem refresh [IsProbabilityMeasure P] (u : Test Ω) :
    (∫ x, Real.exp (u.f x) ∂P) =
      ∫ x, ∫ z, Real.exp (u.f (w.put (x, z))) ∂w.ρ.toMeasure ∂P := by
  have hi := w.fresh.integrable_comp_of_integrable (u.int_exp P)
  have he : (∫ x, Real.exp (u.f x) ∂P) =
      ∫ p, Real.exp (u.f (w.put p)) ∂P.prod w.ρ.toMeasure := by
    conv_lhs => rw [← w.fresh.map_eq]
    rw [integral_map w.fresh.measurable.aemeasurable u.meas.exp.aestronglyMeasurable]
  exact he.trans (integral_prod _ hi)

theorem preserve [IsProbabilityMeasure P] : (w.averaged u).logMean P = u.logMean P := by
  unfold Test.logMean
  rw [w.refresh u]
  exact congrArg Real.log (integral_congr_ae (ae_of_all _ fun x => w.exponential u x))

/-- Multiply the exponential of v by the conditional likelihood
supplied by u. -/
def transfer : Test Ω where
  f x := v.f x + u.f x - (w.averaged u).f x
  meas := (v.meas.add u.meas).sub (w.averaged u).meas
  K := v.K + u.K + (w.averaged u).K
  bound x := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (v.bound x) (u.bound x))) ((w.averaged u).bound x))


theorem normalize [DecidableEq ι] {C : Finset ι} [IsProbabilityMeasure P] {u v : Test Ω} (hu : Uses R (A ∪ B) u.f) (hv : Uses R C v.f)
    (hab : A ⊆ C) (hi : Disjoint C B) : (w.transfer u v).logMean P = v.logMean P := by
  unfold Test.logMean
  rw [w.refresh (w.transfer u v)]
  apply congrArg Real.log
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have he : ∀ z, Real.exp ((w.transfer u v).f (w.put (x, z))) =
      Real.exp (v.f x) * Real.exp (u.f (w.put (x, z))) / Real.exp ((w.averaged u).f x) := by
    intro z
    change Real.exp (v.f (w.put (x, z)) + u.f (w.put (x, z)) -
      (w.averaged u).f (w.put (x, z))) = _
    rw [w.unchanged hv hi, w.unchanged ((w.uses hu).mono hab) hi,
      Real.exp_sub, Real.exp_add]
  simp only [he, integral_div, integral_const_mul]
  rw [← w.exponential u, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

end Refresh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
end
