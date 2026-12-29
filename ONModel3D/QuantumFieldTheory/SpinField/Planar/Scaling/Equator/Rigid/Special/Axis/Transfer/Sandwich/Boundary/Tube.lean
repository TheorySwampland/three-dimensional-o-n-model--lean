module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Interior.Integral
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Ordered.Path
import Mathlib.Tactic.Ring

/-! Compactly supported test readings transfer uniform depth estimates to the real boundary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open Projection.Entire.Energy.Insertion
open scoped ContDiff Topology

private theorem tube_reading_bound {k : ℕ} {F : ComplexConfig 2 k → ℂ} {y : Config 2 k}
    {g₀ : Config 2 k → ℝ} {t B : ℝ} (hg : ContDiff ℝ ∞ g₀) (hc : HasCompactSupport g₀)
    (hB : ∀ x, ‖F (approach x y t)‖ ≤ B) (j : ℕ) :
    ‖Interior.reading F y g₀ j t‖ ≤ B * ∫ x, ‖jet y j g₀ x‖ := by
  have hi : Integrable (fun x => ‖jet y j g₀ x‖) :=
    ((jet_smooth y hg j).continuous.integrable_of_hasCompactSupport (jet_compact y hc j)).norm
  rw [Interior.reading,norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul B) (.of_forall fun x => ?_)
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- A uniform pointwise power bound along the ordered ray controls the boundary of each test reading. -/
theorem ordered_reading_boundary_tendsto {k : ℕ} {F : ℕ → ComplexConfig 2 k → ℂ}
    {g₀ : Config 2 k → ℝ} {a M : ℝ} {b : ℕ → ℂ} {g : ℝ → ℂ} {c : ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) (forwardTube 2 k))
    (hb : ∀ n t, 0 < t → t ≤ 1 → ∀ x, ‖F n (approach x (steps k) t)‖ ≤ M*t^(-a))
    (hg : ContDiff ℝ ∞ g₀) (hc : HasCompactSupport g₀)
    (h0 : ∀ n, Tendsto (Interior.reading (F n) (steps k) g₀ 0) (𝓝[>] 0) (𝓝 (b n)))
    (hpos : ∀ t > (0:ℝ), Tendsto (fun n => Interior.reading (F n) (steps k) g₀ 0 t) atTop (𝓝 (g t)))
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 c)) : Tendsto b atTop (𝓝 c) := by
  refine boundary_tendsto (a := a) (fun n j t ht =>
    Interior.reading_deriv (hF n) (Ordered.forward k) hg hc j ht) ?_ h0 hpos hlim
  intro j
  refine ⟨M * (∫ x, ‖jet (steps k) j g₀ x‖),fun n t ht ht₁ => ?_⟩
  exact (tube_reading_bound hg hc (hb n t ht ht₁) j).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
