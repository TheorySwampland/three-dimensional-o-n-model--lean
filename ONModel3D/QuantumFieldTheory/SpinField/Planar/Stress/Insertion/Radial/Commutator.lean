module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Bracket

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Translation Gram formula on arbitrary magnetic words. The first
derivatives in this identity are Hilbert norm derivatives. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n m : ℕ}
  {x : Config 2 n} {y : Config 2 m}

theorem adjoint' (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (r : Fin m → Fin 2) (hy : Good y) (j : Fin 3) :
    ⟪K G Δ l x j, state G Δ r y⟫_ℝ = ⟪state G Δ l x, P G Δ r y j⟫_ℝ := by
  rw [real_inner_comm, ← adjoint hc r hy l hx, real_inner_comm]

theorem adjoint_deriv (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (r : Fin m → Fin 2) (hy : Good y) (v : Config 2 m) (j : Fin 3) :
    ⟪K G Δ l x j, fderiv ℝ (state G Δ r) y v⟫_ℝ =
    ⟪state G Δ l x, fderiv ℝ (fderiv ℝ (state G Δ r)) y v (translation m j)⟫_ℝ := by
  have h₁ := (hasDerivAt_const (0:ℝ) (K G Δ l x j)).inner ℝ
    (through (state_deriv hc r hy).differentiableAt v)
  have h₂ := (hasDerivAt_const (0:ℝ) (state G Δ l x)).inner ℝ
    (P_deriv hc r hy v j)
  rw [inner_zero_left, add_zero] at h₁ h₂

  have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
    simpa using (ray_deriv y v).continuousAt.tendsto
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually hy.eventually] with t ht'
  exact adjoint' hc l hx r ht' j

theorem gram_P (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (r : Fin m → Fin 2) (hy : Good y) (i j : Fin 3) :
    ⟪P G Δ l x i, P G Δ r y j⟫_ℝ =
      ⟪K G Δ l x j, K G Δ r y i⟫_ℝ +
      (if i = j then 2 * ⟪state G Δ l x, D G Δ r y⟫_ℝ else 0) -
      2 * ⟪state G Δ l x, M G Δ r y i j⟫_ℝ := by
  have h₁ := (hasDerivAt_const (0:ℝ) (P G Δ l x i)).inner ℝ (step_state hc r hy j)
  have h₂ := (hasDerivAt_const (0:ℝ) (state G Δ l x)).inner ℝ (K_step hc r hy i j)
  rw [inner_zero_left, add_zero] at h₁ h₂
  have ht : Tendsto (step y j) (𝓝 0) (𝓝 y) := by
    simpa using (step_deriv y j).continuousAt.tendsto
  have he : (fun t => ⟪P G Δ l x i, state G Δ r (step y j t)⟫_ℝ) =ᶠ[𝓝 0]
      (fun t => ⟪state G Δ l x, K G Δ r (step y j t) i⟫_ℝ) :=

    (ht.eventually hy.eventually).mono fun _ hv => adjoint hc l hx r hv i
  rw [h₁.unique (h₂.congr_of_eventuallyEq he), inner_sub_right, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    ← adjoint_deriv hc l hx r hy, ← adjoint' hc l hx r hy]
  have hk : K G Δ r y i = fderiv ℝ (state G Δ r) y (special y i) +
      specialCoefficient Δ y i • state G Δ r y := rfl
  rw [hk, inner_add_right, real_inner_smul_right]
  by_cases h : i = j
  · simp [h, axis]
  simp [h, axis]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
