module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Price.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral

/-! The inverse weight from changing variables cancels the two-point
chord factors. This preserves the full complex covariance before taking
its norm, so signed tests with overlapping supports are allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Collision QFTInfra.Foundation
open UniqueCFT.Kelvin (Good)

variable {T : RealTest →ₗ[ℝ] RealTest} {μ : FieldLaw 2} {Δ : ℝ}

theorem Acts.pair_eq (ht : Acts Δ T) (hu : UnitCovariance μ Δ)
    {F : Fin 2 → RealTest} (hF : ∀ i, Good (F i)) :
    moment μ [F 0] [F 1] = moment μ [T (F 0)] [T (F 1)] := by
  let G (x : Config 2 2) := powerKernel Δ (x 0) (x 1)
  have he : integrate G F = integrate G (T ∘ F) := by
    rw [ht.integrate_pull G F hF]
    refine integrate_congr hF fun x hx => ?_
    simp only [G, pull, power_positions Δ hx, ← mul_assoc, weight_cancel Δ hx, one_mul]
  exact (covariance_two hu F).trans
    ((congrArg Complex.ofReal he).trans (covariance_two hu (T ∘ F)).symm)

theorem Acts.price_eq (ht : Acts Δ T) (hu : UnitCovariance μ Δ) {f g : RealTest}
    (hf : Good f) (hg : Good g) : Pencil.price μ f g = Pencil.price μ (T f) (T g) := by
  have hF : ∀ i, Good (![f,g] i) := Fin.forall_fin_two.mpr ⟨hf,hg⟩
  exact congrArg norm (ht.pair_eq hu hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
