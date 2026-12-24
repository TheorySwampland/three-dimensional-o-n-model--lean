module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Current
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Form

/-! Finite sums of currents and the quadratic form of the twist kernel. In a
stationary state the form is the contact term minus the mean square of the
current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open MeasureTheory
open scoped InnerProductSpace
open FixedCenter.Large.Spectrum (Table)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The sum of the currents of a finite table. -/
def tableFlow (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (a : Table)
    (σ : SpinConfiguration N) : ℝ := ∑ x ∈ a.support, a x * current β T x.2 x.1 σ

theorem continuous_tableFlow (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (a : Table) :
    Continuous (tableFlow β T a) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (Ward.continuous_current x.2 x.1)

/-- The quadratic form of the twist kernel. -/
def tableForm (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (a : Table) : ℝ :=
  ∑ x ∈ a.support, ∑ y ∈ a.support, a x * a y * twist β ν T T x.2 y.2 (y.1 - x.1)

theorem integrable {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Integrable F ν.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_tableFlow_sq (ht : IsTranslationInvariant ν) (a : Table) :
    (∫ σ, (tableFlow β T a σ)^2 ∂ν.toMeasure) =
      ∑ x ∈ a.support, ∑ y ∈ a.support, a x * a y * Ward.pairing β ν T T x.2 y.2 (y.1 - x.1) := by
  have he (σ : SpinConfiguration N) : (tableFlow β T a σ)^2 = ∑ x ∈ a.support, ∑ y ∈ a.support,
      a x * a y * (current β T x.2 x.1 σ * current β T y.2 y.1 σ) := by
    rw [tableFlow, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hi (x y : Site × Fin 3) : Integrable (fun σ =>
      a x * a y * (current β T x.2 x.1 σ * current β T y.2 y.1 σ)) ν.toMeasure :=
    (Ward.integrable_currents _ _ _ _).const_mul _
  simp only [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, Ward.integral_currents ht]

/-- The form is the contact term minus the mean square of the current. -/
theorem tableForm_eq (ht : IsTranslationInvariant ν) (a : Table) :
    tableForm β ν T a = ∑ x ∈ a.support, a x ^ 2 * Ward.contact β ν T T x.2 -
      ∫ σ, (tableFlow β T a σ)^2 ∂ν.toMeasure := by
  classical
  rw [integral_tableFlow_sq ht, tableForm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Ward.twist_eq, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem x hx fun y _ hy => ?_]
  · rw [ite_eq_left ⟨rfl, sub_self _⟩]
    ring
  · rw [ite_eq_right, mul_zero]
    rintro ⟨h1,h2⟩
    exact hy (Prod.ext (sub_eq_zero.mp h2) h1.symm)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
