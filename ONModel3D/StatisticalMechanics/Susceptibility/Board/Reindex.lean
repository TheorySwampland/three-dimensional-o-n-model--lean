module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! Reindex a local conditional pair, allowing each bond to reverse independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board

open Finset MeasureTheory Filter PhaseDiagram
open FixedCenter.Large
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {k r R : ℕ}

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J α : E → ℝ}

theorem integral_reindex (ρ : Equiv.Perm V) (F : (V → Circle) → ℝ) :
    (∫ z, F (z ∘ ρ) ∂XY.product V) = ∫ z, F z ∂XY.product V := by
  rw [Plane.integral_points,Plane.integral_points]
  exact integral_spinProduct_reindex (N := 2) ρ (fun η => F (XY.points V η))

theorem angle_weight (u v : E → V) (i j : Fin N) (J : E → ℝ) (σ : V → Spin N) (z : V → Circle) :
    XY.angleWeight (Plane.charge u v) (Plane.coupling i j u v J 0 σ) 1 z =
      Real.exp (∑ e, J e * (Plane.radius i j (σ (u e)) * Plane.radius i j (σ (v e))) *
        XY.re (z (u e) / z (v e))) := by
  simp [XY.angleWeight,Fintype.sum_sum_type,Plane.coupling]

variable [DecidableEq V]

def Relabel (u v : E → V) (ρ : Equiv.Perm V) (τ : Equiv.Perm E) : Prop :=
  ∀ e, (u (τ e) = ρ (u e) ∧ v (τ e) = ρ (v e)) ∨
    (u (τ e) = ρ (v e) ∧ v (τ e) = ρ (u e))

theorem angle_weight_reindex (ρ : Equiv.Perm V) (τ : Equiv.Perm E) (he : Relabel u v ρ τ)
    (β : ℝ) (i j : Fin N) (W : Finset V) (σ : V → Spin N) (z : V → Circle) :
    XY.angleWeight (Plane.charge u v)
        (Plane.coupling i j u v (restrict u v (fun _ => β) (W.image ρ)) 0 σ) 1 z =
      XY.angleWeight (Plane.charge u v)
        (Plane.coupling i j u v (restrict u v (fun _ => β) W) 0 (σ ∘ ρ)) 1 (z ∘ ρ) := by
  rw [angle_weight,angle_weight]
  apply congrArg Real.exp
  rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun e _ => ?_
  have hh (x : V) : ρ x ∈ W.image ρ ↔ x ∈ W := by simp
  rcases he e with ⟨hu,hv⟩|⟨hu,hv⟩
  · simp only [restrict,hu,hv,hh,Function.comp_apply]
  simp only [restrict,hu,hv,hh,Function.comp_apply,and_comm]
  rw [mul_comm (Plane.radius i j (σ (ρ (v e)))), XY.real_div, XY.real_div]
  ring

theorem polar_reindex (ρ : Equiv.Perm V) (τ : Equiv.Perm E) (he : Relabel u v ρ τ)
    (β : ℝ) (i j : Fin N) (W : Finset V) (x y : V) (σ : V → Spin N) :
    polar u v i j (restrict u v (fun _ => β) (W.image ρ)) (ρ x) (ρ y) σ =
      polar u v i j (restrict u v (fun _ => β) W) x y (σ ∘ ρ) := by
  let F := XY.angleWeight (Plane.charge u v)
    (Plane.coupling i j u v (restrict u v (fun _ => β) W) 0 (σ ∘ ρ)) 1
  simp only [polar,Plane.bracket,XY.angleAverage,XY.partition,angle_weight_reindex ρ τ he]
  exact congrArg (fun r => Plane.radius i j (σ (ρ x)) * Plane.radius i j (σ (ρ y)) * r)
    (congrArg₂ (fun a b : ℝ => a / b)
      (integral_reindex ρ (fun z => XY.re (z x / z y) * F z))
      (integral_reindex ρ F))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Board
end
