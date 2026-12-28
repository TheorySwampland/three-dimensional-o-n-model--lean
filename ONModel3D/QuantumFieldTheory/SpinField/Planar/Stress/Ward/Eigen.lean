module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Dilation

/-! Weak dilation eigenvalue of the translation charge and of its difference
from a magnetic derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n}

theorem jac_id (u : Point 2) (a b : Fin 3) : jac id u a b = if a = b then 1 else 0 := by
  rw [jac, show (fun z : Point 2 => id z a) = (fun z => z a) by rfl,
    (hasFDerivAt_apply (𝕜 := ℝ) a u).fderiv]
  simp only [ContinuousLinearMap.proj_apply, axis, Pi.single_apply]

theorem transport_id (c : Column) (a : Fin 3) (u : Point 2) :
    transport id c a u = fderiv ℝ (c a) u u + 2 * c a u := by
  simp [transport, jac_id, ite_mul]
  ring

theorem charge_dilation (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    ⟪chargeState hg i b, D G Δ l x⟫_ℝ = (1 + Δ) * ⟪chargeState hg i b, state G Δ l x⟫_ℝ := by
  have hc := physical_regular hg i l hx b
  have he := physical_closed hg i l hx b
  rw [← flux_observed, ← flux_physical hg i l hx b, ← flux_const]
  refine flux_of_transport contDiff_id hc he (observed_admissible _ _ _ _)
    (hc.admissible.scale continuous_const) ?_
  intro a u hu
  obtain ⟨hu₀, hu₁⟩ := transition_inside hu
  rw [transport_id]
  simp only [observed, D, inner_add_right, real_inner_smul_right,
    jointState_derivative hg i _ hu l hx, jointState_inner hg i l _ hu₀ hu₁ hx]
  rw [dilation_correlator hg hx hu₀ hu₁]
  unfold physical
  ring

theorem gradient_dilation (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    ⟪magneticGradient hg i b, D G Δ l x⟫_ℝ =
      (1 + Δ) * ⟪magneticGradient hg i b, state G Δ l x⟫_ℝ := by
  rw [D, inner_add_right, real_inner_smul_right, magneticGradient_derivative hg i b l hx,
    magneticGradient_inner hg i l b hx]
  exact dilation_magnet_derivative hg hx i l b

theorem residual_dilation (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b : Fin 3) :
    ⟪residualState hg i b, D G Δ l x⟫_ℝ =
      (Δ + 1) * ⟪residualState hg i b, state G Δ l x⟫_ℝ := by
  rw [residualState, inner_sub_left, inner_sub_left, charge_dilation hg i l hx,
    gradient_dilation hg i l hx]
  ring

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
