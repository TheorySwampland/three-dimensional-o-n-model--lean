module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Trim.Error

/-! The collision estimate on a single row sequence controls deletion
uniformly over transported tables and smaller separation cutoffs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Kernel)
open Stress.Fixed.Construction Stress.Fixed.Gap.Screen
open Stress.Fixed.Gap.Screen.Approximation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ C ε : ℝ} {n : ℕ → ℕ}

theorem Row.trimMap_error (h : Row ν z K Δ n) (A d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ j : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (f : Site → Site) (w : Site → ℝ), Set.InjOn f (shell (n j) : Set Site) →
      (∀ x ∈ shell (n j), f x ∈ box (A*n j)) → (∀ x ∈ shell (n j), |w x| ≤ A) →
      (∀ x ∈ shell (n j), ∀ y ∈ shell (n j), dist (f x) (f y) ≤ A*dist x y) →
      ∀ P : Poly (n j), P.Bound ν d C →
        (∫ σ, |P.mapEval f w σ - P.trimMapEval δ f w σ|^2 ∂ν.toMeasure) ≤ ε^2 := by
  have hA : 0 < (A:ℝ)+1 := by positivity
  have hu : 0 < ((d:ℝ)+1)*C := by positivity
  obtain ⟨δ₀,hδ,hrow⟩ := h.collision A d (mul_pos hC hA) (div_pos he hu)
  refine ⟨δ₀ / ((A:ℝ)+1),div_pos hδ hA,?_⟩
  filter_upwards [hrow] with j hj δ _ hd f w hf hi hw hl P hp
  refine (table_error P hp (ε := ε/(((d:ℝ)+1)*C)) (fun i => ?_)).trans_eq ?_
  · exact omitted_square (A := A) (δ₀ := δ₀) _ (hp.term i) (hj _ (hp.term i).degree (P.term i).color)
      hd hf hi hw hl
  · rw [mul_div_cancel₀ _ hu.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
