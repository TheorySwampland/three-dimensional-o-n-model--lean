module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place an ordinary template in the actual chart of a spherical
cell. The local metric is uniformly comparable with chord distance
over this whole template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing} {d : Flow.Pattern}


def item (h : Anchor w) (ρ : Spacing) (x : Point 2) := h.center + ρ.val • x

def image (h : Anchor w) (ρ t : Spacing) (d : Flow.Pattern) : Graph :=
  Graph.single h.pole h.norm (d.at t (h.center,ρ))

theorem near (h : Anchor w) {x : Point 2} (hs : ρ.val ≤ 1/4) (hx : radius x ≤ 4) :
    1/5 ≤ Atlas.unit (item h ρ x) := by
  have ht : radius (item h ρ x) ≤ 2*2 := by
    have hi := dist_triangle (Volume.center (item h ρ x)) (Volume.center h.center) (Volume.center 0)
    simp only [Volume.dist_center,sub_zero,item,add_sub_cancel_left,Stress.Geometry.radius_smul
      ρ.property.le] at hi
    unfold item
    linarith only [hi,h.bounded,hs,mul_le_mul_of_nonneg_left hx ρ.property.le]
  have he := Atlas.unit_lower (K := 2) _ ht
  norm_num at he ⊢
  exact he

theorem rate (h : Anchor w) {x y : Point 2} (hs : ρ.val ≤ 1/4)
    (hx : radius x ≤ 4) (hy : radius y ≤ 4) :
    (1/5:ℝ)*(ρ.val*radius (x-y)) ≤
      dist (Atlas.chart h.pole (item h ρ x)) (Atlas.chart h.pole (item h ρ y)) := by
  rw [Atlas.chart_dist]
  have he := Real.sqrt_le_sqrt (mul_le_mul (near h hs hx) (near h hs hy)
    (by norm_num) (Atlas.unit_pos _).le)
  rw [← sq (1/5:ℝ),Real.sqrt_sq (by norm_num)] at he
  have hl : item h ρ x - item h ρ y = ρ.val • (x-y) := by
    rw [item,item,add_sub_add_left_eq_sub,smul_sub]
  rw [hl,Stress.Geometry.radius_smul ρ.property.le]
  exact mul_le_mul_of_nonneg_right he (mul_nonneg ρ.property.le (Real.sqrt_nonneg _))

theorem close (h : Anchor w) (ρ : Spacing) (x : Point 2) :
    dist (Atlas.chart h.pole (item h ρ x)) w ≤ ρ.val*radius x := by
  have h₀ : Atlas.chart h.pole h.center = w := h.point
  have he := Atlas.chart_dist h.pole (item h ρ x) h.center
  rw [h₀] at he
  rw [he,item,add_sub_cancel_left,Stress.Geometry.radius_smul ρ.property.le]
  refine mul_le_of_le_one_left (mul_nonneg ρ.property.le (Real.sqrt_nonneg _)) ?_
  have hk := Real.sqrt_le_sqrt (mul_le_mul (Atlas.unit_le (item h ρ x))
    (Atlas.unit_le h.center) (Atlas.unit_pos _).le zero_le_one)
  rwa [one_mul,Real.sqrt_one] at hk

theorem point (h : Anchor w) (ρ t : Spacing) (d : Flow.Pattern) (i : Fin d.size) :
    (image h ρ t d).point i = Atlas.chart h.pole (item h ρ (d.point i)) := rfl

theorem initial (h : Anchor w) (ρ t : Spacing) (d : Flow.Pattern) (i : Fin d.size) :
    (image h ρ t d).initialScale i = Atlas.unit (item h ρ (d.point i))*(t.val*ρ.val) := rfl

theorem final (h : Anchor w) (ρ t : Spacing) (d : Flow.Pattern) (i : Fin d.size) (B : ℝ) :
    (image h ρ t d).finalScale B i = Atlas.unit (item h ρ (d.point i))*(t.val*ρ.val) := rfl

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
