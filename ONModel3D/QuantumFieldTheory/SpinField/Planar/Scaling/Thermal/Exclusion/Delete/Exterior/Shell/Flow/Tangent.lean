module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Velocity

/-! For the assigned clock the full differential is a rank-one
shear followed by the similarity of the original finite move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

theorem push (h : 0 < scale ρ t x) :
    (scale ρ t x)⁻¹ • ((frame ρ t x) *ᵥ velocity ρ x) =
      velocity ρ (chart ρ t x) :=
  transport_velocity h ρ

theorem frame_orthogonal (h : 0 < scale ρ t x) :
    (frame ρ t x).transpose * frame ρ t x = 1 :=
  rotation h

theorem tangent (h : 0 < scale ρ t x) (w : Point 2) :
    fderiv ℝ (chart ρ t) x w = (scale ρ t x)⁻¹ •
      ((frame ρ t x) *ᵥ shift (fderiv ℝ base x) (velocity ρ x) t w) := by
  have hf := (chart_smooth h).differentiableAt (by simp)
  have hg := (clock_smooth ρ t).differentiable (by simp) x
  refine ((along hf w).unique (displacement hg h w)).trans ?_
  rw [shift,mulVec_add,mulVec_smul,smul_add,smul_comm _ (t * _),push h,
    show velocity ρ (chart ρ t x) = ρ⁻¹ • specialField (chart ρ t x) 2 from rfl,
    smul_smul,clock_derivative,mul_right_comm t]
  rfl

theorem matrix (h : 0 < scale ρ t x) :
    LinearMap.toMatrix' (fderiv ℝ (chart ρ t) x).toLinearMap =
      (scale ρ t x)⁻¹ • (frame ρ t x * update (fderiv ℝ base x) (velocity ρ x) t) := by
  rw [Matrix.ext_iff_mulVec]
  intro w
  rw [LinearMap.toMatrix'_mulVec,smul_mulVec,← mulVec_mulVec,update_mul]
  exact tangent h w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
