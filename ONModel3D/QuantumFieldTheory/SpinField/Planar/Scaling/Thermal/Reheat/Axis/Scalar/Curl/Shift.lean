module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Measure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Derivative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Adjoint

/-! Translating an exterior word with respect to its center differentiates
the reflected word by the special conformal generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState)
open Stress.WardFlux.Single (twist_size)
open scoped Topology InnerProductSpace

theorem outer_shift_deriv {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ) (a : Word) (i : Fin 3) :
    HasDerivAt (fun s : ℝ =>
      ⟪v, outerState G Δ a.label (fun k => a.outer k - s • axis i)⟫_ℝ)
      (a.scale Δ * ⟪v, K G Δ a.label a.point i⟫_ℝ) 0 := by
  have hd := (hasDerivAt_const (0 : ℝ) v).inner ℝ (twist_state hc a.label a.good i)
  rw [inner_zero_left, add_zero] at hd
  refine (hd.const_mul (a.scale Δ)).congr_of_eventuallyEq ?_
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k, pole (a.point k) i s ≠ 0 := by
    refine eventually_all.mpr fun k => ?_
    have hk : pole (a.point k) i 0 ≠ 0 := by
      rw [pole_zero]
      exact inv_ne (a.nonzero k)
    exact (pole_deriv (a.point k) i).continuousAt.tendsto.eventually_ne hk
  filter_upwards [hne] with s hs
  change ⟪v, size Δ (twist a.point i s) • state G Δ a.label (twist a.point i s)⟫_ℝ =
    a.scale Δ * ⟪v, multiplier Δ a.point i s • state G Δ a.label (twist a.point i s)⟫_ℝ
  rw [twist_size a.good i Δ s hs, real_inner_smul_right, real_inner_smul_right,
    show size Δ a.point = a.scale Δ from rfl]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
