module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sampling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! The integrated dot-product kernel fixes the complex-field unit.
The limiting covariance has no extra mass on the diagonal, already at
the weak endpoint. Square convergence only needs strictness afterwards. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {K : Point 2 → Point 2 → ℝ}

/-- Contact control uses an exponent strictly between twice the dimension
and three, so this step also works when the dimension is three quarters. -/
theorem Input.integrate (h : Input ν S z μ Δ) (hg : GridLimit ν z K)
    (hm : Measurable (Function.uncurry K)) (f g : RealTest) :
    let F := fun u : Point 2 × Point 2 => K u.1 u.2 * f u.1 * g u.2
    Integrable F ∧ pair μ f g = ∫ u, F u := by
  let F := fun u : Point 2 × Point 2 => K u.1 u.2 * f u.1 * g u.2
  let G (a : Spacing) := fun u : Point 2 × Point 2 =>
    grid ν z a u.1 u.2 * f (rounded a u.1) * g (rounded a u.2)
  obtain ⟨C, hC, hc⟩ := h.toRegular.dominated (p := 2) (by linarith only [h.upper])
  let B := fun u : Point 2 × Point 2 =>
    C * ((1 + ‖u.1-u.2‖ ^ (-(2:ℝ))) * gridBound f u.1 * gridBound g u.2)
  have hi : Integrable B :=
    (integrable_envelope (p := 2) (by norm_num) (by norm_num) f g).const_mul C
  have hb : ∀ᶠ a in atBot, ∀ u : Point 2 × Point 2, u.1 ≠ u.2 → ‖G a u‖ ≤ B u := by
    filter_upwards [hc, tendsto_spacing_zero.eventually_le_const zero_lt_one] with a ha ha'
    intro u hu
    have hd := ha _ _ hu
    have h₁ := rounded_le f ha' u.1
    have h₂ := rounded_le g ha' u.2
    simp only [G, B, Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul hd h₁ (abs_nonneg _) ((abs_nonneg _).trans hd)) h₂
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans h₁))
  have ht (u : Point 2 × Point 2) (hu : u.1 ≠ u.2) :
      Tendsto (fun a => G a u) atBot (𝓝 (F u)) :=
    ((hg.tendsto_grid hu).mul (f.continuous.continuousAt.tendsto.comp
      (tendsto_rounded u.1))).mul (g.continuous.continuousAt.tendsto.comp (tendsto_rounded u.2))
  have ha := tendsto_spacing_zero.eventually_le_const zero_lt_one
  constructor
  · refine hi.mono'
      ((hm.mul (f.continuous.measurable.comp measurable_fst)).mul
        (g.continuous.measurable.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [ae_ne] with u hu
    exact le_of_tendsto (ht u hu).norm (hb.mono fun _ h' => h' u hu)
  · refine tendsto_nhds_unique_of_eventuallyEq (h.tendsto_pair f g)
      (tendsto_integral_filter_of_dominated_convergence (F := G) (f := F) B
        (ha.mono fun a ha' => (integrable_pair_grid ν z f g a ha').aestronglyMeasurable)
        (hb.mono fun _ h' => ae_ne.mono h') hi (ae_ne.mono ht)) ?_
    exact ha.mono fun a ha' => pair_grid h.free h.raw z f g a ha'

private theorem measurable_power (Δ : ℝ) : Measurable (Function.uncurry (powerKernel Δ)) := by
  unfold Function.uncurry powerKernel radius
  fun_prop

theorem Input.unit_covariance (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    UnitCovariance μ Δ := by
  intro f g
  obtain ⟨hi, he⟩ := h.integrate hg (measurable_power Δ) f g
  exact ⟨hi, (magnetic_pair h.free h.raw h.limit f g).trans (congrArg Complex.ofReal he)⟩

theorem Input.power (h : Input ν S z μ Δ) :
    ∃ c : ℝ, 0 < c ∧ GridLimit ν z (fun x y => c * powerKernel Δ x y) := by
  obtain ⟨K, hg, hp⟩ := h.sampling
  obtain ⟨c, hc⟩ := h.radial hp
  have hl : GridLimit ν z (fun x y => c * powerKernel Δ x y) := by
    intro x y hxy
    dsimp only
    rw [← hc x y hxy]
    exact hg x y hxy
  refine ⟨c, ?_, hl⟩
  have ht : 0 < pair μ plateau plateau := by
    unfold pair windowPair
    simp only [← sq]
    exact mul_pos two_pos (h.nondegenerate.2 0 plateau plateau_ne_zero)
  rw [(h.integrate hl (measurable_const.mul (measurable_power Δ)) plateau plateau).2] at ht
  by_contra! hn
  refine ht.not_ge (integral_nonpos fun u => ?_)
  have hv : 0 ≤ powerKernel Δ u.1 u.2 :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hv)
      (plateau_nonneg _)) (plateau_nonneg _)

theorem Input.normalize (h : Input ν S z μ Δ) :
    ∃ w ρ, Input ν S w ρ Δ ∧ GridLimit ν w (powerKernel Δ) := by
  obtain ⟨c, hc, hg⟩ := h.power
  let d : Spacing := ⟨(Real.sqrt c)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hc)⟩
  refine ⟨_, _, h.adjust d, ?_⟩
  intro x y hxy a ha u v hu hv
  have ht := (hg x y hxy a ha u v hu hv).const_mul (d.val ^ 2)
  have he : d.val ^ 2 * c = 1 := by
    change (Real.sqrt c)⁻¹ ^ 2 * c = 1
    rw [inv_pow, Real.sq_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  rw [← mul_assoc, he, one_mul] at ht
  simpa only [Collision.adjust, mul_pow, mul_assoc] using ht

/-- A single choice of units for all lattice and continuum conclusions. -/
theorem exists_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) :
    ∃ z μ Δ, Input ν S z μ Δ ∧ GridLimit ν z (powerKernel Δ) ∧ UnitCovariance μ Δ := by
  obtain ⟨z, μ, Δ, h⟩ := exists_input hν hS hf
  obtain ⟨w, ρ, hr, hg⟩ := h.normalize
  exact ⟨w, ρ, Δ, hr, hg, hr.unit_covariance hg⟩

theorem Regular.localSquare (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hs : Δ < 3/4) : LocalSquare ν z Δ := by
  obtain ⟨p, hp, hp'⟩ := exists_between (show 2 * Δ < 3/2 by linarith only [hs])
  exact localSquare_of_grid hg (h.dominated hp) (by linarith only [hp, h.lower]) hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
