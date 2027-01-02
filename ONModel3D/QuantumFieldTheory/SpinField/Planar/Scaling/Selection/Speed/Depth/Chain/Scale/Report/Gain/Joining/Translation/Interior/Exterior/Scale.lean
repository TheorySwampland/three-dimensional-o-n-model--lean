module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Template
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A shell of radius s carries a third power from changing units. The sixth power of the source distance remains in physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Finset Network Network.Flow
open Network.Flow.Mark (Book Space)
open Network.Flow.Room (Enclosure)
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine (Covariant)
open Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain (unit_position)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} (b : Book κ) (K : Point 2 → Space J →ₗ[J] J)
    (μ : Module.Dual ℝ J) (i : κ)
local notation "U₀" => Network.Flow.Frame.unit

set_option maxHeartbeats 1100000

open Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Affine (point)
open Stress.Geometry (radius_smul)

theorem front_scale (hK : Covariant K) {R C : ℝ}
    (h : ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y → |μ (K y (b.front J U₀ i))| ≤ C * (QFTInfra.Foundation.radius y)⁻¹ ^ 6)
    (g : Flow.Sphere) (hg : g.1 = 0) (y : Point 2) (hy : R*g.2.val ≤ QFTInfra.Foundation.radius y) :
    |μ (K y (b.front J g i))| ≤ C*g.2.val^3*(QFTInfra.Foundation.radius y)⁻¹^6 := by
  have hs := g.2.property
  have h₁ := hK (g.2.val⁻¹ • y) g (b.front J U₀ i)
  have hp : point g (g.2.val⁻¹ • y) = y := by
    rw [point,hg,zero_add,smul_inv_smul₀ hs.ne']
  rw [hp,b.front_position,unit_position] at h₁
  have hv := h (g.2.val⁻¹ • y) (by
    rw [radius_smul (inv_pos.mpr hs).le,inv_mul_eq_div,le_div_iff₀ hs]
    exact hy)
  rw [← h₁,map_smul,smul_eq_mul,abs_mul,abs_of_pos (pow_pos hs 3),
    radius_smul (inv_pos.mpr hs).le,mul_inv,inv_inv] at hv
  refine le_of_mul_le_mul_left (hv.trans_eq ?_) (pow_pos hs 3)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
