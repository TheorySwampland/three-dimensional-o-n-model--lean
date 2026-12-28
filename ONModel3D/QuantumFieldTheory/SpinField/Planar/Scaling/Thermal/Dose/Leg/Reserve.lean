module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Parity

/-! Separate the two signs in the one-step preparation. The
remaining radius is measured after the reserved step, so the
second channel has a fixed normalization factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step)

theorem Geometry.separate (h : Geometry K Δ) (ht : UnitRadius t) (i : Fin 3)
    (x y : Magnetic K Δ) :
    let T := flow (magneticExtension K) Δ t
    ⟪x,T y⟫_ℝ = ⟪mean i x,T (mean i y)⟫_ℝ + ⟪deviation i x,T (deviation i y)⟫_ℝ ∧
    ⟪x,T (flip K Δ i y)⟫_ℝ =
      ⟪mean i x,T (mean i y)⟫_ℝ - ⟪deviation i x,T (deviation i y)⟫_ℝ := by
  dsimp only
  have he := h.flip_inner i x (flow (magneticExtension K) Δ t y)
  rw [h.flip_flow ht] at he
  have hf := h.flip_inner i x (flow (magneticExtension K) Δ t (flip K Δ i y))
  rw [h.flip_flow ht,h.flip_twice] at hf
  simp only [mean,deviation,map_smul,map_add,map_sub,real_inner_smul_left,
    real_inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,he,hf]
  constructor <;> ring

theorem reserve_step (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (n * Δ) * Real.exp (-Δ) = (step (n-1)^Δ)⁻¹ := by
  rw [← Real.exp_add,step,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    ← Real.exp_neg,Nat.cast_sub hn,Nat.cast_one]
  congr 1
  ring

theorem reserve_radius (i : Fin 3) (n : ℕ) (hn : 1 ≤ n) :
    radius (location i)^2 * step (n-1) = step n := by
  rw [pole_radius,sq,← Real.exp_add,step,step,← Real.exp_add,Nat.cast_sub hn,Nat.cast_one]
  congr 1
  ring

theorem reserve_odd (n : ℕ) (hn : 1 ≤ n) (x y : Magnetic K Δ) :
    step n * ((step (n-1)^(Δ+1))⁻¹ * ⟪Real.exp (1/2) • x,
      flow (magneticExtension K) Δ (step (n-1)) (Real.exp (1/2) • y)⟫_ℝ) =
    (step (n-1)^Δ)⁻¹ * ⟪x,flow (magneticExtension K) Δ (step (n-1)) y⟫_ℝ := by
  have he : step n * (step (n-1)^(Δ+1))⁻¹ * Real.exp (1/2) * Real.exp (1/2) =
      (step (n-1)^Δ)⁻¹ := by
    simp only [step,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_neg,
      ← Real.exp_add,Nat.cast_sub hn,Nat.cast_one]
    congr 1
    ring
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
