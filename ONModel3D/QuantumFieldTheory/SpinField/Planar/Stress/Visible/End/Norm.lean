module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Gram
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! The norm seen across the reflecting sphere is bounded by the
ordinary second moment. For a two-factor outer state each factor
therefore costs only its ordinary fourth-moment norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

namespace Table

variable {A : Table ι} {B : Table κ}

theorem square_invert (hw : WardMoments μ) (hl : ConformalLaw μ Δ) (ha : A.good) :
    (∫ φ, ((A.invert Δ).value φ)^2 ∂μ.toMeasure) =
      ∫ φ, (A.value φ)^2 ∂μ.toMeasure := by
  simp_rw [sq, ← value_join]
  rw [invert, ← map_join]
  exact expectation_invert hw hl (ha.join ha)

theorem radial_sq (hw : WardMoments μ) (hl : ConformalLaw μ Δ)
    (hm : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (ha : A.valid) :
    ‖vector (magneticExtension K) Δ A‖^2 ≤ ∫ φ, (A.value φ)^2 ∂μ.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, gram hw hm hc ha ha]
  have h := abs_integral_mul_le_sqrt ((A.invert Δ).square_integrable hw)
    (A.square_integrable hw)
  rw [square_invert hw hl ha.good, Real.mul_self_sqrt
    (integral_nonneg fun _ => sq_nonneg _)] at h
  exact (le_abs_self _).trans h

theorem square_join (hw : WardMoments μ) (A : Table ι) (B : Table κ) :
    (∫ φ, ((A.join B).value φ)^2 ∂μ.toMeasure) ≤ (normFour μ A * normFour μ B)^2 := by
  have hA : Integrable (fun φ => ((A.value φ)^2)^2) μ.toMeasure := by
    simpa only [← pow_mul, Nat.reduceMul] using A.fourth_integrable hw
  have hB : Integrable (fun φ => ((B.value φ)^2)^2) μ.toMeasure := by
    simpa only [← pow_mul, Nat.reduceMul] using B.fourth_integrable hw
  have h := abs_integral_mul_le_sqrt hA hB
  simp only [← pow_mul, Nat.reduceMul] at h
  simp only [value_join, mul_pow, normFour_sq]
  exact (le_abs_self _).trans h

theorem radial_join (hw : WardMoments μ) (hl : ConformalLaw μ Δ)
    (hm : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (hab : (A.join B).valid) :
    ‖vector (magneticExtension K) Δ (A.join B)‖ ≤ normFour μ A * normFour μ B :=
  le_of_sq_le_sq ((radial_sq hw hl hm hc hab).trans (square_join hw A B))
    (mul_nonneg (normFour_nonneg μ A) (normFour_nonneg μ B))

theorem radial_outer (hw : WardMoments μ) (hl : ConformalLaw μ Δ)
    (hm : RepresentsCompactMoments μ K)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ha : A.good) (hb : B.good) (hab : ((A.join B).invert Δ).valid) :
    ‖vector (magneticExtension K) Δ ((A.join B).invert Δ)‖ ≤ normFour μ A * normFour μ B := by
  have h := radial_sq hw hl hm hc hab
  rw [square_invert hw hl (ha.join hb)] at h
  exact le_of_sq_le_sq (h.trans (square_join hw A B))
    (mul_nonneg (normFour_nonneg μ A) (normFour_nonneg μ B))

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
