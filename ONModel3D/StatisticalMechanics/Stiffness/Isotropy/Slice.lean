module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Spectral
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Section

/-! Positive forms at a fixed tangential momentum. A function on the momentum
cube defines a Hermitian form on finitely supported functions of the plane.
When the form is positive, so is the integral over the normal momentum at
every point of continuity of the slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Ward
open scoped ComplexConjugate

/-- Each slice is bounded and almost every point of it depends continuously
on the tangential momentum. -/
theorem continuousAt_slice {Φ : ℝ → (Fin 2 → ℝ) → ℂ} {p : Fin 2 → ℝ} {C : ℝ}
    (hm : ∀ q, Measurable fun t => Φ t q) (hC : ∀ t q, ‖Φ t q‖ ≤ C)
    (hc : ∀ᵐ t ∂(volume.restrict (Icc (-Real.pi) Real.pi)), ContinuousAt (Φ t) p) :
    ContinuousAt (fun q => ∫ t in Icc (-Real.pi) Real.pi, Φ t q) p :=
  continuousAt_of_dominated (bound := fun _ => C)
    (.of_forall fun q => (hm q).aestronglyMeasurable)
    (.of_forall fun q => .of_forall fun t => hC t q) (integrable_const _) hc

/-- A positive real form is positive on complex coefficients. -/
theorem complex_form {ι : Type} (S : Finset ι) (Q : ι → ι → ℝ)
    (h : ∀ a : ι → ℝ, 0 ≤ ∑ i ∈ S, ∑ j ∈ S, a i * a j * Q i j) (a : ι → ℂ) :
    0 ≤ (∑ i ∈ S, ∑ j ∈ S, conj (a i) * a j * (Q i j : ℂ)).re := by
  refine (add_nonneg (h fun i => (a i).re) (h fun i => (a i).im)).trans_eq ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_mul_ofReal, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem sum_exchange {ι κ : Type} (S : Finset ι) (s : Finset κ) (f : ι → κ → ι → κ → ℂ) :
    ∑ i ∈ S, ∑ x ∈ s, ∑ j ∈ S, ∑ y ∈ s, f i x j y =
      ∑ x ∈ s, ∑ y ∈ s, ∑ i ∈ S, ∑ j ∈ S, f i x j y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The Hermitian form of a function on the cube, restricted to the plane. -/
def PlanePositive (Ψ : Momentum → ℂ) : Prop :=
  ∀ (s : Finset (Fin 2 → ℤ)) (d : (Fin 2 → ℤ) → ℂ), 0 ≤ (∑ x ∈ s, ∑ y ∈ s,
    conj (d x) * d y * ∫ k in zone, wave (Fin.cons 0 (y - x) : Site) k * Ψ k).re

theorem slice_nonneg {Ψ : Momentum → ℂ} (hm : Measurable Ψ) {C : ℝ} (hC : ∀ k, ‖Ψ k‖ ≤ C)
    (hΨ : PlanePositive Ψ) {p : Fin 2 → ℝ} (hp : p ∈ interior (cube 2))
    (hc : ∀ᵐ t ∂(volume.restrict (Icc (-Real.pi) Real.pi)),
      ContinuousAt (fun q : Fin 2 → ℝ => Ψ (Fin.cons t q)) p) :
    0 ≤ (∫ t in Icc (-Real.pi) Real.pi, Ψ (Fin.cons t p)).re := by
  let G (q : Fin 2 → ℝ) := ∫ t in Icc (-Real.pi) Real.pi, Ψ (Fin.cons t q)
  have hi : IntegrableOn Ψ (cube 3) := Measure.integrableOn_of_bounded (M := C)
    (isCompact_Icc : IsCompact zone).measure_lt_top.ne hm.aestronglyMeasurable (.of_forall hC)
  have hG : IntegrableOn G (cube 2) := (slice_integral hi).1
  have hcG : ContinuousAt G p := continuousAt_slice (Φ := fun t q => Ψ (Fin.cons t q))
    (fun q => hm.comp (continuous_cons q).measurable) (fun t q => hC _) hc
  have hw (y : Fin 2 → ℤ) : (∫ k in zone, wave (Fin.cons 0 y : Site) k * Ψ k) =
      ∫ q in cube 2, wave y q * G q := by
    refine (slice_integral (integrable_wave hi _)).2.trans (integral_congr_ae (.of_forall fun q => ?_))
    simp only [wave_cons, G]
    exact integral_const_mul _ _
  refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_peak hp hG hcG)) (.of_forall fun n => ?_)
  rw [Function.comp_apply, Complex.smul_re, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.mpr (integral_nonneg fun k => pow_nonneg (bell_nonneg p k) n)) ?_
  rw [integral_bell p n hG, Finset.sum_comm]
  refine (hΨ (peak p ^ n).coeff.support (peak p ^ n).coeff).trans_eq ?_
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  rw [hw]
  ring

/-- A polynomial in the level is integrated against the cosine coefficients. -/
theorem hankel_of_slice {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-Real.pi) Real.pi))
    (h : ∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∫ t in Icc (-Real.pi) Real.pi,
      f t * ∑ i, ∑ j, c i * c j * Real.cos (((i.val + j.val : ℕ) + 1 : ℝ) * t)) :
    HankelForm (coefficient f) := by
  intro N c
  refine (h N c).trans_eq ?_
  have hi (i j : Fin N) : Integrable (fun t => c i * c j *
      (f t * Real.cos (((i.val + j.val : ℕ) + 1 : ℝ) * t)))
        (volume.restrict (Icc (-Real.pi) Real.pi)) :=
    (hf.mul_bdd (c := 1) (by fun_prop) (.of_forall fun φ => Real.abs_cos_le_one _)).const_mul _
  have he (t : ℝ) : f t * ∑ i, ∑ j, c i * c j * Real.cos (((i.val + j.val : ℕ) + 1 : ℝ) * t) =
      ∑ i, ∑ j, c i * c j * (f t * Real.cos (((i.val + j.val : ℕ) + 1 : ℝ) * t)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
