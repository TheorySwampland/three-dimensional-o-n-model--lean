module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Variance

/-! The mean square of a finite sum of currents is bounded by a constant times
the sum of the squared coefficients, and the mean product of two such sums by
the Cauchy–Schwarz inequality. The set of bonds may be prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open FixedCenter.Large.Spectrum (Table)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N}

/-- The table with given coefficients on a finite set of bonds. -/
def tableOn (P : Finset (Site × Fin 3)) (f : Site × Fin 3 → ℝ) : Table :=
  Finsupp.onFinset P (fun x => if x ∈ P then f x else 0) fun x hx => by
    by_contra h
    exact hx (ite_eq_right h)

theorem sum_tableOn (P : Finset (Site × Fin 3)) (f : Site × Fin 3 → ℝ)
    (h : Site × Fin 3 → ℝ → ℝ) (h0 : ∀ x, h x 0 = 0) :
    ∑ x ∈ (tableOn P f).support, h x (tableOn P f x) = ∑ x ∈ P, h x (f x) := by
  have he (x : Site × Fin 3) (hx : x ∈ P) : tableOn P f x = f x := by
    rw [tableOn, Finsupp.onFinset_apply, ite_eq_left hx]
  have hs : (tableOn P f).support ⊆ P := Finsupp.support_onFinset_subset
  rw [Finset.sum_subset hs fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx, h0]]
  exact Finset.sum_congr rfl fun x hx => by rw [he x hx]

theorem contact_le (hβ : 0 ≤ β) (T : SpinSpace N →L[ℝ] SpinSpace N) (j : Fin 3) :
    Ward.contact β ν T T j ≤ β * ‖T‖^2 := by
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have hc : Continuous fun σ : SpinConfiguration N => ⟪T (σ 0).val, T (σ (Pi.single j 1)).val⟫_ℝ :=
    (T.continuous.comp (Ward.continuous_site _)).inner (T.continuous.comp (Ward.continuous_site _))
  refine (integral_mono (integrable hc) (integrable_const (‖T‖^2)) fun σ => ?_).trans_eq (by simp)
  have h (x : Site) : ‖T (σ x).val‖ ≤ ‖T‖ := by
    simpa [norm_eq_of_mem_sphere] using T.le_opNorm (σ x).val
  refine (real_inner_le_norm _ _).trans ?_
  rw [sq]
  exact mul_le_mul (h _) (h _) (norm_nonneg _) (norm_nonneg _)

theorem integral_currents_sq_le (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (P : Finset (Site × Fin 3)) (f : Site × Fin 3 → ℝ) :
    (∫ σ, (∑ x ∈ P, f x * current β T x.2 x.1 σ)^2 ∂ν.toMeasure) ≤
      β * ‖T‖^2 * ∑ x ∈ P, f x ^ 2 := by
  have h := tableForm_nonneg hβ hν hT (tableOn P f)
  rw [tableForm_eq hν.stationary, sub_nonneg,
    sum_tableOn P f (fun x s => s^2 * Ward.contact β ν T T x.2) (fun x => by ring)] at h
  have he (σ : SpinConfiguration N) : tableFlow β T (tableOn P f) σ =
      ∑ x ∈ P, f x * current β T x.2 x.1 σ :=
    sum_tableOn P f (fun x s => s * current β T x.2 x.1 σ) (fun x => zero_mul _)
  simp only [he] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_comm (β * _)]
  exact mul_le_mul_of_nonneg_left (contact_le hβ.le T x.2) (sq_nonneg _)

/-- The Cauchy–Schwarz inequality for continuous observables. -/
theorem abs_integral_mul_le {F G : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G) :
    |∫ σ, F σ * G σ ∂ν.toMeasure| ≤
      Real.sqrt (∫ σ, F σ ^ 2 ∂ν.toMeasure) * Real.sqrt (∫ σ, G σ ^ 2 ∂ν.toMeasure) := by
  have h := Infrared.integral_product_sq_le ν hF hG
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  refine Real.abs_le_sqrt (h.trans_eq (mul_comm _ _))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
