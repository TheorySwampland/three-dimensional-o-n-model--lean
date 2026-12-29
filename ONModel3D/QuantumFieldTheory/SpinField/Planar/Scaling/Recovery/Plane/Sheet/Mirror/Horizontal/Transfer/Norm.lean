module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound
import Mathlib.Tactic.Linarith

/-! The reflected self-pairing controls the norm of a reading compressed
to the time-zero plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Horizontal

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Time (Bounded bounded_memLp readLp project)
open scoped ComplexConjugate InnerProductSpace

local notation "Config" => SpinConfiguration 2

theorem project_le_one {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {F : Config → ℂ} {b : Bool} (hF : Measurable[observed 2 (half b 0 0)] F) (hFb : Bounded F)
    (hunit : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1) :
    ‖project (readLp ν F hF hFb)‖ ≤ 1 := by
  let u := project (readLp ν F hF hFb)
  have hmem := bounded_memLp ν (hF.mono (observed_le 2 _) le_rfl) hFb
  have hmean : ⇑u.val =ᵐ[ν.toMeasure] mean ν 0 0 F :=
    hmem.condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le
  have hF' : Measurable[observed 2 (half (!(!b)) 0 0)] F := by cases b <;> exact hF
  have hs := reflected_square hν (b := !b) hmem hF'
  have hsq : (‖u‖ ^ 2 : ℝ) = ∫ σ, ‖mean ν 0 0 F σ‖ ^ 2 ∂ν.toMeasure := by
    change ‖u.val‖ ^ 2 = _
    have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u.val
    rw [L2.inner_def] at he
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at he
    refine (Complex.ofReal_injective he).symm.trans (integral_congr_ae ?_)
    filter_upwards [hmean] with σ hσ
    rw [hσ]
  rw [hs, Complex.norm_real, Real.norm_eq_abs, ← hsq, abs_of_nonneg (sq_nonneg _)] at hunit
  change ‖u‖ ≤ 1
  nlinarith only [hunit, norm_nonneg u]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Horizontal
end
