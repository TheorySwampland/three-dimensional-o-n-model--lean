module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Envelope
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Bound

/-! Adding at most two observations. The same constant applies to every
finite graph and every choice of retained sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T : Type} [DecidableEq T] {S R : Finset T}

theorem extend_bound (C : ℝ) (h : S ⊆ R) (hc : (R \ S).card ≤ 2)
    {Y : T → ℝ} (hy : ∀ i, |Y i| ≤ 1) {f : (S → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x => phi S Y x * f x)) :
    Integrable (fun x => phi R Y x * Real.exp (C * extra S R x) * f (project h x)) ∧
      (∫ x, phi R Y x * Real.exp (C * extra S R x) * f (project h x)) ≤
        (1 + 4 * tiltMax (2*|C|)) * ∫ x, phi S Y x * f x := by
  obtain ⟨hint', hle⟩ := integral_majorant h hc hy hf hint (2 * |C|)
  have hm : Continuous (fun x => Real.exp (C * extra S R x)) :=
    (continuous_const.mul (continuous_extra _ _)).rexp
  have hmono (x : R → ℝ) := mul_le_mul_of_nonneg_left (exp_extra_le C hc x)
    (mul_nonneg (phi_nonneg R Y x) (hf (project h x)))
  have hmain : Integrable (fun x => phi R Y x * f (project h x) * Real.exp (C * extra S R x)) := by
    refine hint'.mono' ((projected h Y hint).1.aestronglyMeasurable.mul
      hm.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (phi_nonneg _ _ _) (hf _))
      (Real.exp_pos _).le)]
    exact hmono x
  simp_rw [mul_right_comm (phi R Y _) (Real.exp _)]
  exact ⟨hmain, (integral_mono hmain hint' hmono).trans hle⟩

theorem extend (C : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ {T : Type} [Fintype T] [DecidableEq T] {S R : Finset T} (h : S ⊆ R),
    (R \ S).card ≤ 2 → ∀ {Y : T → ℝ}, (∀ i, |Y i| ≤ 1) →
    ∀ {f : (S → ℝ) → ℝ}, (∀ x, 0 ≤ f x) → Integrable (fun x => phi S Y x * f x) →
    Integrable (fun x => phi R Y x * Real.exp (C * extra S R x) * f (project h x)) ∧
      (∫ x, phi R Y x * Real.exp (C * extra S R x) * f (project h x)) ≤
        K * ∫ x, phi S Y x * f x := by
  have := tiltMax_pos (2*|C|)
  refine ⟨1 + 4 * tiltMax (2*|C|), by positivity, ?_⟩
  exact fun h hc _ hy _ hf hint => extend_bound C h hc hy hf hint

omit [DecidableEq T] in
theorem integrable_weight (S : Finset T) (Y : T → ℝ) {f : (S → ℝ) → ℝ}
    (hf : Integrable f) : Integrable (fun x => phi S Y x * f x) := by
  refine hf.bdd_mul (c := Five.Heat.pdf 1 (0 : S → ℝ) 0)
    (continuous_phi_right S Y).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (phi_nonneg _ _ _), phi_pdf]
  exact Five.Heat.pdf_le _ _ _

theorem extend_offset (C b : ℝ) (h : S ⊆ R) (hc : (R \ S).card ≤ 2)
    {Y : T → ℝ} (hy : ∀ i, |Y i| ≤ 1) {f : (S → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x => phi S Y x * f x)) :
    Integrable (fun x => phi R Y x * Real.exp (C * (b + extra S R x)) * f (project h x)) ∧
      (∫ x, phi R Y x * Real.exp (C * (b + extra S R x)) * f (project h x)) ≤
        (Real.exp (C*b) * (1 + 4 * tiltMax (2*|C|))) * ∫ x, phi S Y x * f x := by
  obtain ⟨hi, he⟩ := extend_bound C h hc hy hf hint
  have hmul (x : R → ℝ) :
      phi R Y x * Real.exp (C * (b + extra S R x)) * f (project h x) =
        Real.exp (C*b) * (phi R Y x * Real.exp (C * extra S R x) * f (project h x)) := by
    rw [mul_add, Real.exp_add]
    ring
  simp_rw [hmul]
  rw [integral_const_mul, mul_assoc (Real.exp (C*b)) (1 + _)]
  exact ⟨hi.const_mul _, mul_le_mul_of_nonneg_left he (Real.exp_pos _).le⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
