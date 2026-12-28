module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered two-point boundary values on the inversion regions

The right-hand field in the strict future carries the positive boundary
phase. Time reversal exchanges the two orders, and the spacelike pair
has no phase. The diagonal value is immaterial for the integral.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion

open Critical Critical.Reconstruction QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom MeasureTheory Complex ClosedSubmodule
open UniqueCFT.Diamond (minkowski)
open scoped InnerProductSpace Real ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {x y : Point 2} {Δ c : ℝ}

def orderPhase (Δ : ℝ) (x y : Point 2) : ℂ :=
  if 0 < minkowski (x-y) (x-y) then
    if x 0 < y 0 then conj (phaseFactor Δ) else phaseFactor Δ
  else 1

def orderedKernel (Δ c : ℝ) (x y : Point 2) : ℂ :=
  orderPhase Δ x y * (c * |minkowski (x-y) (x-y)| ^ (-Δ) : ℝ)

def ordered (Δ c : ℝ) (f g : RealTest) (p : Point 2 × Point 2) : ℂ :=
  (f p.1 : ℂ) * ((g p.2 : ℂ) * orderedKernel Δ c p.1 p.2)

def TwoPoint (J : JointField 2 E (Fin 2)) (Δ c : ℝ) : Prop :=
  ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    Integrable (ordered Δ c f g) ∧ ⟪leg J 0 f, leg J 0 g⟫_ℂ = ∫ p, ordered Δ c f g p

theorem phase_norm (Δ : ℝ) : ‖phaseFactor Δ‖ = 1 := by
  simp [phaseFactor, norm_exp]

theorem phase_cancel (Δ : ℝ) : phaseFactor Δ * conj (phaseFactor Δ) = 1 := by
  rw [Complex.mul_conj, normSq_eq_norm_sq, phase_norm]
  simp

theorem ordered_re (Δ c : ℝ) (x y : Point 2) :
    (orderedKernel Δ c x y).re = realKernel Δ c x y := by
  have h : (phaseFactor Δ).re = Real.cos (π * Δ) := by
    simp [phaseFactor, exp_re]
  rw [orderedKernel, mul_re, ofReal_im, mul_zero, sub_zero, ofReal_re]
  simp only [orderPhase, realKernel]
  split
  · split <;> simp only [conj_re, h] <;> ring
  · simp

theorem TwoPoint.quadratic (ht : TwoPoint J Δ c) : Quadratic J Δ c := by
  intro f hf
  obtain ⟨hi, he⟩ := ht f f hf hf
  have h : density Δ c f = fun p => (ordered Δ c f f p).re := by
    funext p
    simp only [density, ordered, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ordered_re]
  rw [h]
  refine ⟨hi.re, Eq.trans ?_ (integral_re hi).symm⟩
  change ‖leg J 0 f‖ ^ 2 = (∫ p, ordered Δ c f f p).re
  rw [← he, ← inner_real_eq_re_inner, real_inner_self_eq_norm_sq]

private theorem ordered_gap (hx : x ∈ region)
    (h : 1 + ‖plane y‖ < |y 0|) : 0 < minkowski (x-y) (x-y) := by
  change |x 0| + ‖plane x‖ < 1 at hx
  have h₁ : ‖plane (x-y)‖ ≤ ‖plane x‖ + ‖plane y‖ := norm_sub_le (plane x) (plane y)
  have h₂ : |y 0| - |x 0| ≤ |(x-y) 0| := by
    rw [Pi.sub_apply, abs_sub_comm]
    exact abs_sub_abs_le_abs_sub _ _
  rw [interval, sub_pos]
  exact (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr (by linarith)

theorem space_phase (Δ : ℝ) (hx : x ∈ region) (hy : y ∈ region) (hm : minkowski y y < 0) :
    1 * orderPhase Δ x (point false y) = 1 := by
  have h := spacelike hy hm x hx
  have he (z : Point 2) : square z = -minkowski z z := by
    simp [square, metric, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ, minkowski]
    ring
  rw [Spacelike, he, neg_pos] at h
  rw [orderPhase, ite_eq_right (not_lt.mpr h.le), one_mul]

theorem future_phase (Δ : ℝ) (hx : x ∈ region) (hy : y ∈ region)
    (hm : 0 < minkowski y y) (ht : 0 < y 0) :
    phaseFactor Δ * orderPhase Δ x (point false y) = 1 := by
  have h : 1 + ‖plane (point false y)‖ < point false y 0 := positive hy hm ht
  have he := ordered_gap hx (h.trans_le (le_abs_self _))
  have h₁ : |x 0| + ‖plane x‖ < 1 := hx
  have h₂ : x 0 < point false y 0 := by
    linarith only [h, h₁, le_abs_self (x 0), norm_nonneg (plane x), norm_nonneg (plane (point false y))]
  rw [orderPhase, ite_eq_left he, ite_eq_left h₂, phase_cancel]

theorem past_phase (Δ : ℝ) (hx : x ∈ region) (hy : y ∈ region)
    (hm : 0 < minkowski y y) (ht : y 0 < 0) :
    conj (phaseFactor Δ) * orderPhase Δ x (point false y) = 1 := by
  have h : 1 + ‖plane (point true y)‖ < point true y 0 := negative hy hm ht
  have hr : timeMirror (point true y) = point false y := by
    rw [point, point, map_smul]
    rfl
  have hs : 1 + ‖plane (point false y)‖ < -(point false y 0) := by
    rw [← hr, show plane (timeMirror (point true y)) = plane (point true y) from
      turn_plane false _, timeMirror_apply]
    simpa [timeReflection] using h
  have he := ordered_gap hx (hs.trans_le (neg_le_abs _))
  have h₁ : |x 0| + ‖plane x‖ < 1 := hx
  have h₂ : point false y 0 < x 0 := by
    linarith only [hs, h₁, neg_le_abs (x 0), norm_nonneg (plane x), norm_nonneg (plane (point false y))]
  rw [orderPhase, ite_eq_left he, ite_eq_right (not_lt.mpr h₂.le), mul_comm, phase_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
end
