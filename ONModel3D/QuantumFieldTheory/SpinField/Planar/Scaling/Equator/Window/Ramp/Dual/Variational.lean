module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Definition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Unbounded log likelihoods can be used in the bounded-test
formula by truncation. The two dominating functions are integrable
under different measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual

open MeasureTheory Finset UniqueCFT.Entropy

open Filter
open scoped Topology ENNReal

variable {ι Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    {A : Finset ι} {R : Agreement ι Ω} {f : Ω → ℝ}

private def truncate (hf : Measurable f) (n : ℕ) : Test Ω where
  f x := max (-(n : ℝ)) (min (f x) n)
  meas := measurable_const.max (hf.min measurable_const)
  K := n
  bound x := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (min_le_right _ _)⟩

private theorem truncate_abs (hf : Measurable f) (n : ℕ) (x : Ω) :
    ‖(truncate hf n).f x‖ ≤ ‖f x‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_max_of_le_right (le_min (neg_abs_le _) (by
    exact (neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg _))),
    max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (abs_nonneg _))
      ((min_le_left _ _).trans (le_abs_self _))⟩

private theorem truncate_exp (hf : Measurable f) (n : ℕ) (x : Ω) :
    ‖Real.exp ((truncate hf n).f x)‖ ≤ Real.exp (f x) + 1 := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total (-(n : ℝ)) (min (f x) n) with h|h
  · exact (Real.exp_le_exp.mpr (show (truncate hf n).f x ≤ f x from
      max_le (h.trans (min_le_left _ _)) (min_le_left _ _))).trans (le_add_of_nonneg_right zero_le_one)
  · have he : (truncate hf n).f x ≤ 0 := (max_le le_rfl h).trans (neg_nonpos.mpr (Nat.cast_nonneg _))
    exact (Real.exp_le_one_iff.mpr he).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private theorem truncate_limit (hf : Measurable f) (x : Ω) :
    Tendsto (fun n => (truncate hf n).f x) atTop (𝓝 (f x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)] with n hn
  exact (show max (-(n : ℝ)) (min (f x) n) = f x by
    rw [min_eq_left (abs_le.mp hn).2, max_eq_right (abs_le.mp hn).1]).symm

theorem variational [IsProbabilityMeasure P] (h : BddAbove (values R P Q A))
    (hf : Measurable f) (hu : Uses R A f) (hi : Integrable f Q)
    (he : Integrable (fun x => Real.exp (f x)) P)
    (hp : 0 < ∫ x, Real.exp (f x) ∂P) :
    (∫ x, f x ∂Q) - Real.log (∫ x, Real.exp (f x) ∂P) ≤ cost R P Q A := by
  have h₁ : Tendsto (fun n => ∫ x, (truncate hf n).f x ∂Q) atTop (𝓝 (∫ x, f x ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (truncate hf n).meas.aestronglyMeasurable) hi.norm
      (fun n => ae_of_all _ (truncate_abs hf n)) (ae_of_all _ (truncate_limit hf))
  have h₂ : Tendsto (fun n => ∫ x, Real.exp ((truncate hf n).f x) ∂P) atTop
      (𝓝 (∫ x, Real.exp (f x) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun x => Real.exp (f x) + 1)
      (fun n => (truncate hf n).meas.exp.aestronglyMeasurable) (he.add (integrable_const _))
      (fun n => ae_of_all _ (truncate_exp hf n))
      (ae_of_all _ fun x => (truncate_limit hf x).rexp)
  refine le_of_tendsto (h₁.sub (h₂.log hp.ne')) (Eventually.of_forall fun n =>
    le_csSup h ⟨truncate hf n, ?_, rfl⟩)
  intro x y hxy
  simp only [truncate, hu x y hxy]

/-- Jensen with the integrability of the exponential obtained from
its strictly positive integral. -/
theorem jensen [IsProbabilityMeasure Q] (hi : Integrable f Q)
    {b : ℝ} (he : (∫ x, Real.exp (f x) ∂Q) = Real.exp b) : (∫ x, f x ∂Q) ≤ b := by
  have h : Integrable (fun x => Real.exp (f x)) Q := by
    by_contra hn
    rw [integral_undef hn] at he
    exact Real.exp_ne_zero b he.symm
  rw [← Real.exp_le_exp, ← he]
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hi h

theorem exp_of_lintegral (hf : Measurable f) {b : ℝ}
    (he : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂P) = ENNReal.ofReal (Real.exp b)) :
    Integrable (fun x => Real.exp (f x)) P ∧ (∫ x, Real.exp (f x) ∂P) = Real.exp b := by
  have hn : 0 ≤ᵐ[P] (fun x => Real.exp (f x)) := ae_of_all _ fun _ => (Real.exp_pos _).le
  refine ⟨⟨hf.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · rw [he]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hn hf.exp.aestronglyMeasurable, he,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem upper [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (u : Test Ω) (hi : Integrable f Q)
    (he : (∫ x, Real.exp (u.f x - f x) ∂Q) = ∫ x, Real.exp (u.f x) ∂P) :
    u.value P Q ≤ ∫ x, f x ∂Q := by
  have h := jensen (f := fun x => u.f x - f x)
    ((u.integrable Q).sub hi) (he.trans (u.exp_mean P).symm)
  rw [integral_sub (u.integrable Q) hi] at h
  unfold Test.value
  linarith

/-- A density need only compute the joint law on the observed labels.
No global absolute continuity of the two laws is required. -/
structure Density (R : Agreement ι Ω) (P Q : Measure Ω) (A : Finset ι)
    (f : Ω → ℝ) : Prop where
  meas : Measurable f
  use : Uses R A f
  finite : Integrable f Q
  formula : ∀ g : Ω → ℝ, Measurable g → Uses R A g →
    (∫ x, g x ∂Q) = ∫ x, g x * Real.exp (f x) ∂P

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Density.bound (h : Density R P Q A f) (u : Test Ω) (hu : Uses R A u.f) :
    u.value P Q ≤ ∫ x, f x ∂Q := by
  apply upper u h.finite
  rw [h.formula (fun x => Real.exp (u.f x - f x)) (u.meas.sub h.meas).exp (fun x y hxy => by simp only [hu x y hxy, h.use x y hxy])]
  simp only [← Real.exp_add, sub_add_cancel]

theorem Density.compute (h : Density R P Q A f) :
    cost R P Q A = ∫ x, f x ∂Q := by
  have he := h.formula (fun _ => 1) measurable_const (fun _ _ _ => rfl)
  simp only [integral_const, probReal_univ, one_smul, one_mul] at he
  have hi : Integrable (fun x => Real.exp (f x)) P := by
    by_contra hn
    rw [integral_undef hn] at he
    exact one_ne_zero he
  have hp : 0 < ∫ x, Real.exp (f x) ∂P := he ▸ zero_lt_one
  apply le_antisymm (cost_le h.bound)
  have hb : BddAbove (values R P Q A) := by
    refine ⟨∫ x, f x ∂Q, ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact h.bound u hu
  have ha := variational hb h.meas h.use h.finite hi hp
  rwa [← he, Real.log_one, sub_zero] at ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual
end
