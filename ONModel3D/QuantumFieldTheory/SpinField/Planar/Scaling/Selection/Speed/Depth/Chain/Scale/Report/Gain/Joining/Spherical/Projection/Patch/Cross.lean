module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Apart
import Mathlib.Tactic.Linarith

/-! An outer word and the inner graph belong to the same chart
region but have disjoint protected balls. Compare every pair of
occurrences before pooling. -/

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
    {s r : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}


variable {u : I → Space} {x : I} {d : Flow.Pattern}

theorem away (h : Anchor w) {y : Point 2} (hs : ρ.val ≤ 1/4)
    (hy : radius y ≤ 4) (hh : 2 < radius y) :
    ρ.val/2 < dist (Atlas.chart h.pole (item h ρ y)) w := by
  have he := Atlas.chart_dist h.pole (item h ρ y) h.center
  have h₀ : Atlas.chart h.pole h.center = w := h.point
  rw [h₀] at he
  have ht : 1/2 ≤ Atlas.unit h.center := h.half
  have hv : 1/4 ≤ Real.sqrt (Atlas.unit (item h ρ y)*Atlas.unit h.center) := by
    have hu := mul_le_mul (near h hs hy) ht (by norm_num) (Atlas.unit_pos _).le
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/4) (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_pos (Atlas.unit_pos _) (Atlas.unit_pos _)).le]
    linarith only [hu]
  rw [he]
  have hi : item h ρ y - h.center = ρ.val • y := add_sub_cancel_left _ _
  rw [hi,Stress.Geometry.radius_smul ρ.property.le]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hv
    (mul_nonneg ρ.property.le (Real.sqrt_nonneg _)))
  linarith only [mul_lt_mul_of_pos_left hh ρ.property]

def Separated (M : Model F) (g f : Graph) :=
  ∀ i j, M.guard*g.finalScale F.ratio.val i + M.guard*f.finalScale F.ratio.val j <
    dist (g.point i) (f.point j)

theorem outside (h : Anchor (u x)) (hd : Tiny M t) (hs : ρ.val ≤ 1/4)
    (hu : 4*M.radius*s ≤ ρ.val) (hh : ∀ i, 2 < radius (d.point i) ∧ radius (d.point i) < 4)
    (hg : M.Valid u s {x} g) :
    Separated M g (image h ρ t d) := by
  intro i j
  change Fin d.size at j
  have hv := away h hs (hh j).2.le (hh j).1
  have h₁ := dist_triangle ((image h ρ t d).point j) (g.point i) (u x)
  rw [dist_comm _ (g.point i)] at h₁
  have h₂ : ρ.val/2 < dist ((image h ρ t d).point j) (u x) := hv
  linarith only [h₂,h₁,Arm.old hg i,size h hd F.ratio.val ρ d j,
    show 0 < ρ.val from ρ.property,hu]

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
