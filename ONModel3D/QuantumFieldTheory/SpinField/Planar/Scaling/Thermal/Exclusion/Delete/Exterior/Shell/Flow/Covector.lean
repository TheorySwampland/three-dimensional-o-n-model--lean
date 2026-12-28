module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Field

/-! Compute the gradient of the transported cutoff with the full
Jacobian factor included. The normal vanishes everywhere beyond the
image of the transition shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
variable {S : Finset (Point 2)} (h : Ready ρ t)
include h

theorem Ready.pull_derivative (S : Finset (Point 2)) (x w : Point 2) :
    fderiv ℝ (coefficient S ρ t) (total (t*ρ⁻¹) x) (fderiv ℝ (total (t*ρ⁻¹)) x w) =
      fderiv ℝ (cutoff S) x w := by
  have hd := fderiv_comp x ((h.coefficient_smooth S).differentiable (by simp) _)
    (h.close.smooth.differentiable (by simp) x)
  rw [h.pull] at hd
  exact DFunLike.congr_fun hd.symm w

theorem Ready.normal (hx : x ∈ region (Point 2)) (S : Finset (Point 2)) (w : Point 2) :
    Shell.normal S ρ t x w = weight ρ t x * fderiv ℝ (coefficient S ρ t) (chart ρ t x)
      ((scale ρ t x)⁻¹ • (frame ρ t x *ᵥ w)) := by
  have hs := h.scale_pos hx
  let K (v : Point 2) :=
    fderiv ℝ (coefficient S ρ t) (chart ρ t x) ((scale ρ t x)⁻¹ • (frame ρ t x *ᵥ v))
  have he (v : Point 2) : fderiv ℝ (cutoff S) x v =
      K v + (t*fderiv ℝ base x v) * K (velocity ρ x) := by
    rw [← h.pull_derivative,(agreement hx ρ t).self_of_nhds,(agreement hx ρ t).fderiv_eq,
      tangent hs,shift,mulVec_add,mulVec_smul,smul_add,smul_comm _ (t * _),
      map_add]
    simp only [K,map_smul,smul_eq_mul]
  change Shell.normal S ρ t x w = weight ρ t x * K w
  rw [Shell.normal,minor,he w,he (velocity ρ x)]
  unfold weight ratio
  ring

theorem Ready.flat (hx : x ∉ region (Point 2)) (S : Finset (Point 2)) :
    fderiv ℝ (coefficient S ρ t) (total (t*ρ⁻¹) x) = 0 := by
  obtain ⟨D,hD⟩ := h.close.regular x
  ext v
  obtain ⟨w,rfl⟩ := D.surjective v
  have he := h.pull_derivative S x w
  rw [hD.fderiv,gradient_outside hx] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
