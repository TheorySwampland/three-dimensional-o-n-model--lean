module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Update
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Row
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Reading

/-! Pairing with a reading of the exterior, in the true spin law.
Only one of the two readings needs to be centered. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open MeasureTheory Synchronous
open Determinant (predict)
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond (ball)
open scoped InnerProductSpace

variable (ν : State) (X Y : Reading) {r : ℝ}

theorem vec_eq : vec ν X = Line.read ν X := rfl

theorem inner_vec : ⟪vec ν X,vec ν Y⟫_ℝ = E ν (X*Y) := Line.inner_read _ _ _

theorem inner_exterior (h : DependsOn Y (ball r : Set Site)ᶜ) (v : Space ν) :
    ⟪P ν r v,vec ν Y⟫_ℝ = ⟪v,vec ν Y⟫_ℝ := by
  rw [P_inner,P_fixed ν h]

theorem cov_eq (h : DependsOn Y (ball r : Set Site)ᶜ) :
    cov ν X Y = ⟪P ν r (Line.centered ν X),vec ν Y⟫_ℝ := by
  rw [inner_exterior ν Y h,Line.cov_inner]
  rfl

theorem cov_le (h : DependsOn Y (ball r : Set Site)ᶜ) :
    |cov ν X Y| ≤ D ν (Line.center ν X) r * ‖vec ν Y‖ := by
  rw [cov_eq ν X Y h]
  exact abs_real_inner_le_norm _ _

theorem E_le (h : DependsOn Y (ball r : Set Site)ᶜ) :
    |E ν (X*Y)| ≤ D ν X r * ‖vec ν Y‖ := by
  rw [← inner_vec, ← inner_exterior ν Y h]
  exact abs_real_inner_le_norm _ _

theorem row_cov_le (ν : State) (U X Y : Reading) {N k : ℕ}
    (hY : DependsOn Y (ball ((2:ℝ)^k*N) : Set Site)ᶜ) :
    |cov ν X Y| ≤ ‖(row ν N U).P k (Line.centered ν X)‖ * ‖Line.read ν Y‖ :=
  cov_le ν X Y hY

variable {ν} {β : ℝ} {A : Finset Site}

theorem mean_predict (hg : IsGibbsState β ν) (A : Finset Site) (X : Reading) :
    E ν (predict β A X) = E ν X :=
  (PhaseDiagram.gibbs_reading hg A X).symm

theorem mul_predict (hg : IsGibbsState β ν) (X Y : Reading)
    (hY : DependsOn Y (A : Set Site)ᶜ) :
    E ν (predict β A X * Y) = E ν (X * Y) := by
  rw [← inner_vec, ← inner_vec, ← project_vec hg, Submodule.inner_starProjection_left_eq_right]
  rw [Submodule.starProjection_eq_self_iff.mpr (vec_mem ν hY)]

theorem cov_predict (hg : IsGibbsState β ν) (X Y : Reading)
    (hY : DependsOn Y (A : Set Site)ᶜ) :
    cov ν (predict β A X) Y = cov ν X Y := by
  rw [cov, mean_predict hg, mul_predict hg X Y hY]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
