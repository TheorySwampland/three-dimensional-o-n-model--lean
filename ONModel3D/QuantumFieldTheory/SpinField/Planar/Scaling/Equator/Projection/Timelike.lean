module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exterior
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Shrinking a polar orbit to a future point

The real source can have either sign. Its smearing measure can be
supported on a time axis. The bounded point kernel is needed only
against a fixed Hermitian word, with no uniformity over the words.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom Complex ClosedSubmodule Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology Real BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D F : Set (Point 2)} {Δ : ℝ}

def phaseFactor (Δ : ℝ) : ℂ := Complex.exp (-(π : ℂ) * Δ * I)

namespace Axis

/-- Evaluate the unscaled source on progressively narrower copies of a
continuous point kernel. -/
theorem shrink {μ : Measure (Point 2)} {g : Point 2 → ℝ} (hg : Integrable g μ)
    (k : Point 2 →ᵇ ℂ) (z : Point 2) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, (g u : ℂ) * k (z + δ n • u) ∂μ) atTop
      (𝓝 ((∫ u, g u ∂μ : ℝ) * k z)) := by
  rw [← integral_complex_ofReal, ← integral_mul_const]
  refine tendsto_integral_of_dominated_convergence (fun u => ‖g u‖ * ‖k‖)
    (fun n => hg.ofReal.aestronglyMeasurable.mul
      (show Continuous (fun u => k (z + δ n • u)) by fun_prop).aestronglyMeasurable)
    (hg.norm.mul_const _) (fun n => Eventually.of_forall fun u => ?_)
    (Eventually.of_forall fun u => ?_)
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (k.norm_coe_le_norm _) (norm_nonneg _)
  · have h : Tendsto (fun n => z + δ n • u) atTop (𝓝 z) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := z)).add (hδ.smul (tendsto_const_nhds (x := u)))
    exact tendsto_const_nhds.mul ((k.continuous.tendsto z).comp h)

variable {L : ClosedSubmodule ℝ E} {q : ℝ → E}

/-- A finite-width matrix element formula. The translation R takes the
chosen cone tip to z. Its inverse puts the local trials inside the cone.
The coefficient absorbs the real magnetic scaling and the Jacobian. -/
def Narrows (J : JointField 2 E (Fin 2)) (D F : Set (Point 2))
    (Δ : ℝ) (L : ClosedSubmodule ℝ E) (q : ℝ → E) (k : E → Point 2 →ᵇ ℂ) : Prop :=
  ∃ (μ : Measure (Point 2)) (g : Point 2 → ℝ) (δ : ℕ → ℝ),
    Integrable g μ ∧ (∫ u, g u ∂μ) ≠ 0 ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ z ∈ F, ∃ R : E ≃ₗᵢ[ℂ] E, (∀ y ∈ trials J D, R.symm y ∈ L) ∧
      ∀ᶠ n in atTop, ∃ s c : ℝ, ∀ y ∈ trials J D,
        phaseFactor Δ * (∫ u, (g u : ℂ) * k y (z + δ n • u) ∂μ) =
          (c : ℂ) * ⟪y, R (q s)⟫_ℂ

variable {k : E → Point 2 →ᵇ ℂ}

theorem Narrows.point (h : Narrows J D F Δ L q k) (hq : ∀ s, q s ∈ L.symplComp)
    {y : E} (hy : y ∈ trials J D) {z : Point 2} (hz : z ∈ F) :
    (phaseFactor Δ * k y z).im = 0 := by
  obtain ⟨μ, g, δ, hg, hm, hδ, hr⟩ := h
  obtain ⟨R, hr, he⟩ := hr z hz
  have ht := (Complex.continuous_im.tendsto _).comp
    ((shrink hg (k y) z hδ).const_mul (phaseFactor Δ))
  have h₀ : (phaseFactor Δ * ((∫ u, g u ∂μ : ℝ) * k y z)).im = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [he] with n hn
    obtain ⟨s, c, hs⟩ := hn
    change 0 = (phaseFactor Δ * _).im
    rw [hs y hy, ← R.symm.inner_map_map y, R.symm_apply_apply, mul_im,
      mem_symplComp_iff.mp (hq s) _ (hr y hy), ofReal_im, mul_zero, zero_mul, add_zero]
  rw [mul_left_comm, mul_im, ofReal_im, zero_mul, add_zero, ofReal_re] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left hm

/-- Smearing the point identity gives a phased future leg in the polar
space of the entire local word space. -/
theorem Narrows.future (h : Narrows J D F Δ L q k) (hq : ∀ s, q s ∈ L.symplComp)
    (hk : ∀ y ∈ trials J D, ∀ f, Inside F f →
      ⟪y, leg J 0 f⟫_ℂ = ∫ z, (f z : ℂ) * k y z)
    {T : ClosedSubmodule ℝ E} (hd : (T : Set E) ⊆ closure (Submodule.span ℝ (trials J D) : Set E))
    {f : RealTest} (hf : Inside F f) :
    phaseFactor Δ • leg J 0 f ∈ T.symplComp := by
  refine symplectic_of_trials hd fun y hy => ?_
  rw [inner_smul_right, hk y hy f hf, ← integral_const_mul, ← conj_eq_iff_im, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : f z = 0
  · simp [hz]
  · have hz' := hf.2 (subset_tsupport ⇑f (show z ∈ Function.support ⇑f from hz))
    rw [mul_left_comm, map_mul, conj_ofReal, conj_eq_iff_im.mpr (h.point hq hy hz')]

end Axis
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
