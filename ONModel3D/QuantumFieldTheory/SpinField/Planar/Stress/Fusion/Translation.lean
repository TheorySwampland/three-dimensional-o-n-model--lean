module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Translation.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Translation.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Residual

/-!
# From the radial translation charge to every magnetic slot

First move the marked point to the origin and rescale the configuration.
The scalar factor relating the two fluxes is exactly the factor
relating the corresponding directional derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open RadialBridge


variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

/-- The identity on the fixed radial shell alone determines the
translation charge on every sufficiently small annulus. -/
theorem translation_of_radial (hg : G.IsConformal (fun _ => Δ))
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (h : ∀ n (i : Fin 2) (l : Fin n → Fin 2) (x : Config 2 n), Insertion.Radial.Good x →
      ∀ b, translation G (Fin.cons i l) 0 b 4 (Fin.cons 0 (inversion ∘ x)) =
        fderiv ℝ (fun z => G (n + 1) (Fin.cons (.inl i) (.inl ∘ l))
          (Fin.cons z (inversion ∘ x))) 0 (axis b)) : Translation G K := by
  intro m l y j hy i b
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have he := h n (l i) (remove i l) _ (radial_good hy i) b
    rw [undo_exterior] at he
    have hf := translation_scale hg hy l i b
    rw [he, derivative_scale hg hG hy.injective] at hf
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos (magnify_pos j) _).ne' hf.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
