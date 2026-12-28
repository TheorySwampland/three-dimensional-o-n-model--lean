module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition

/-! # Radial bounds for the Gaussian tests of a singular two-point function -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

section Radial

variable {d : ℕ} {r p : ℝ}

theorem heat_pos {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) :
    0 < heat r x := Real.exp_pos _

theorem continuous_heat {E : Type*} [NormedAddCommGroup E] (r : ℝ) :
    Continuous (heat (E := E) r) := by unfold heat; fun_prop

theorem radial_integrable (hd : 0 < d) (hr : 0 < r) (hp : -(d:ℝ) < p) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ p * heat r x) := by
  let : NeZero d := ⟨hd.ne'⟩
  apply (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (f := fun y : ℝ => y ^ p * Real.exp (-r * y ^ 2))).mpr
  rw [finrank_euclideanSpace_fin]
  have he : -1 < ((d - 1 : ℕ) : ℝ) + p := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    linarith
  refine (integrableOn_rpow_mul_exp_neg_mul_sq hr he).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.rpow_add (show 0 < t from ht), Real.rpow_natCast, smul_eq_mul, mul_assoc]

theorem heat_integrable (hd : 0 < d) (hr : 0 < r) :
    Integrable (heat (E := EuclideanSpace ℝ (Fin d)) r) := by
  simpa using radial_integrable hd hr (show -(d:ℝ) < 0 by exact neg_neg_of_pos (by positivity))

theorem heat_mass (hd : 0 < d) (hr : 0 < r) :
    0 < ∫ x : EuclideanSpace ℝ (Fin d), heat r x :=
  integral_pos_of_integrable_nonneg_ne_zero (continuous_heat r) (heat_integrable hd hr)
    (fun x => (heat_pos r x).le) (heat_pos r 0).ne'

end Radial

variable {a b : Space} {r q : ℝ} {g : Space → ℝ}

theorem Growth.measurable (h : Growth q g) : Measurable g := by
  exact measurable_of_continuousOn_compl_singleton 0
    fun x hx => (h.cont x hx).continuousWithinAt

theorem Growth.test_integrable (h : Growth q g) (hr : 0 < r) {n : ℕ}
    (hn : 2*q < 3 + n) (f : Space → ℝ) (hf : Continuous f)
    (hf' : ∀ x, |f x| ≤ ‖x‖ ^ n) :
    Integrable (fun x => heat r x * f x * g x) := by
  obtain ⟨C,hC,hg⟩ := h.bound
  have h₁ := radial_integrable (d := 3) (by decide) hr
    (show -(↑(3 : ℕ) : ℝ) < n by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)])
  have h₂ := radial_integrable (d := 3) (by decide) hr
    (show -(↑(3 : ℕ) : ℝ) < (n:ℝ) + -2*q by push_cast; linarith)
  refine ((h₁.add h₂).const_mul C).mono'
    (((continuous_heat r).mul hf).measurable.mul h.measurable).aestronglyMeasurable ?_
  filter_upwards [volume.ae_ne (0 : Space)] with x hx
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos r x),
    Real.rpow_add (norm_pos_iff.mpr hx), Real.rpow_natCast, Pi.add_apply]
  calc
    _ ≤ heat r x * ‖x‖ ^ n * (C * (1 + ‖x‖ ^ (-2*q))) := by
      have hpos := heat_pos r x
      gcongr
      · exact hf' x
      · exact hg x hx
    _ = _ := by ring

theorem Growth.moment_integrable (h : Growth q g) (hr : 0 < r)
    {n : ℕ} (hn : 2*q < 3 + n) (ha : ‖a‖ = 1) :
    Integrable (fun x => heat r x * ⟪a,x⟫_ℝ ^ n * g x) := by
  refine h.test_integrable hr hn _ (by fun_prop) fun x => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [ha] using abs_real_inner_le_norm a x) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
