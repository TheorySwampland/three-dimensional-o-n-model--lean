module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Ward
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

/-! A speed estimate with the common insertion tested only on
separated reference pairs. The close pairs were removed using the
two-point susceptibility, independently of any Ward comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {β ξ τ δ B r q C : ℝ}

theorem bound_of_ward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) (hH : ∀ᶠ t in atTop, 0 ≤ H t)
    (hβ : β < ξ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t)))
    (hr' : 0 < r) (h₀ : 0 ≤ q) (h₁ : q < 1) (hC : 0 ≤ C)
    (h : ∀ᶠ t in atTop, ∃ T : Insertion (spacing t),
      T.Ward ν i.l i.f q (C * (H t + error ξ t ^ r)) (C * error ξ t ^ r) ∧
      PairWard T ν p (width ξ τ t) q (C * (H t + error ξ t ^ r)) (C * error ξ t ^ r)) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) := by
  obtain ⟨P, hP, hp'⟩ := mass_bound hν i.f
  obtain ⟨Q, hQ, hq'⟩ := mass_bound hν (fun _ : Fin 2 => p)
  obtain ⟨L, K, D, hL, hK, -, hc⟩ := comparison hν hS hp i hξ hξ₁ hτ hδ hB hr
  have hq := sub_pos.mpr h₁
  let J := (C + i.n * 27 * (1 - q)⁻¹ * C * P) + K * (C + 2 * 27 * (1 - q)⁻¹ * C * Q)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine (bound_iff hν hS hp i hH hβ hξ hξ₁ hτ hδ hB hr).mpr ⟨J, hJ, ?_⟩
  filter_upwards [hc, h, hH, width_bounds hξ hξ₁ hτ, Speed.error_rpow_le hβ hr']
    with t hcoeff ht ht' hw hε
  obtain ⟨T, hf, hg⟩ := ht
  have he := Real.rpow_pos_of_pos (Speed.error_pos ξ t) r
  have hD : 0 ≤ C * (H t + error ξ t ^ r) := by positivity
  have hF := T.ward_bound hν h₀ h₁ hD (hp' _) hf
  have hY := hg.bound hν hw.1 h₀ h₁ hD (hq' _)
  refine (Estimate.cancel (hL.trans_le hcoeff.1) hcoeff.2.1 hF hY).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) hJ)
  have hE := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ht' : error ξ t ^ r ≤ H t + error ξ t ^ r) hC
  exact (add_le_add (add_le_add hE le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) hK)).trans_eq (by unfold J; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
