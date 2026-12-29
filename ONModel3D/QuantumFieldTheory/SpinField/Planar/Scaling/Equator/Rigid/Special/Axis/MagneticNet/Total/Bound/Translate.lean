module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Independent real-time translations preserve heat sandwich control
and commute with the time averages. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open MeasureTheory
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}

def realConjugate (C : ℂ → E →L[ℂ] E) (t : ℝ) (B : E →L[ℂ] E) : E →L[ℂ] E :=
  C (t : ℂ) * B * C (-(t : ℂ))

private theorem Clock.commute_time (h : Clock C Ω) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    C z * C w = C w * C z := by
  rw [← h.add hz hw, add_comm, h.add hw hz]

private theorem Clock.sandwich_real (h : Clock C Ω) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im)
    (u : ℝ) (B : E →L[ℂ] E) :
    C z * realConjugate C u B * C w = realConjugate C u (C z * B * C w) := by
  unfold realConjugate
  calc
    _ = (C z * C (u : ℂ)) * B * (C (-(u : ℂ)) * C w) := by simp only [mul_assoc]
    _ = _ := by
      rw [h.commute_time hz (show 0 ≤ (u : ℂ).im by simp),
        h.commute_time (show 0 ≤ (-(u : ℂ)).im by simp) hw]
      simp only [mul_assoc]

private theorem Clock.real_conjugate_norm_le (h : Clock C Ω) (u : ℝ) (B : E →L[ℂ] E) :
    ‖realConjugate C u B‖ ≤ ‖B‖ := by
  refine (norm_mul_le _ _).trans ?_
  calc
    _ ≤ (‖C (u : ℂ)‖ * ‖B‖) * ‖C (-(u : ℂ))‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖B‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (h.bound (by simp)) (norm_nonneg _))
        (h.bound (by simp)) (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
    _ = _ := by simp

theorem Clock.controlled_translate (h : Clock C Ω) {k : ℕ} {A : ℝ}
    {B : ℕ → Fin k → E →L[ℂ] E} (hc : Controlled C B A)
    (j : ℕ → ℕ) (u : ℕ → Fin k → ℝ) :
    Controlled C (fun n i => realConjugate C (u n i) (B (j n) i)) A := by
  refine ⟨hc.1, fun n i s hs h₁ => ?_⟩
  have hi : 0 ≤ ((s : ℂ) * Complex.I).im := by simpa using hs.le
  rw [damp, h.sandwich_real hi hi]
  exact (h.real_conjugate_norm_le _ _).trans (hc.2 (j n) i s hs h₁)

theorem Clock.average_translate (h : Clock C Ω) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (u : ℝ) (B : E →L[ℂ] E) :
    average h hχ hc (realConjugate C u B) = realConjugate C u (average h hχ hc B) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [average_apply]
  change _ = C (u : ℂ) (average h hχ hc B (C (-(u : ℂ)) x))
  rw [average_apply, ← (C (u : ℂ)).integral_comp_comm
    (average_integrable h hχ hc B (C (-(u : ℂ)) x))]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change χ t • (C (t : ℂ) * realConjugate C u B * C (-(t : ℂ))) x =
    C (u : ℂ) (χ t • (C (t : ℂ) * B * C (-(t : ℂ))) (C (-(u : ℂ)) x))
  rw [h.sandwich_real (show 0 ≤ (t : ℂ).im by simp) (show 0 ≤ (-(t : ℂ)).im by simp)]
  exact ((C (u : ℂ)).restrictScalars ℝ).map_smul _ _ |>.symm

theorem Clock.real_conjugate_self (h : Clock C Ω) (u : ℝ) {B : E →L[ℂ] E}
    (hB : IsSelfAdjoint B) : IsSelfAdjoint (realConjugate C u B) := by
  have hs (t : ℝ) : star (C (t : ℂ)) = C (-(t : ℂ)) := by
    simpa only [Complex.conj_ofReal] using (h.adjoint (z := (t : ℂ)) (by simp)).symm
  have hs' : star (C (-(u : ℂ))) = C (u : ℂ) := by
    simpa only [Complex.ofReal_neg, neg_neg] using hs (-u)
  rw [IsSelfAdjoint, realConjugate, star_mul, star_mul, hs, hs', hB.star_eq, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
