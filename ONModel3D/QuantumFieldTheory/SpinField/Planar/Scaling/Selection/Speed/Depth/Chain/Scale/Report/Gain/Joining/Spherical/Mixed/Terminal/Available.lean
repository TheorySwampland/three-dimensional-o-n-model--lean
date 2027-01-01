module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every possible template point in the native paid family belongs
to the common chart. The transferred table is needed only on such
families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


open Speed.Depth.Radial.Magnetic.Word
open Stress.Geometry (radius_smul)
variable {κ : Type} {F : Frame κ} {τ : Spacing} {p : Network.Flow.Pattern}

variable {K : ℝ} {x₀ : Item}

variable {B K₀ : ℝ} {u : Sphere} {v : Family} {i n : ℕ}

variable {g : Graph} {S : ℝ} {y₀ : Item}

variable {j : Fin g.word.1} {d s : ℝ}

def Available (F : Frame κ) (z w : Atlas.Space) (x : Item) :=
  ∀ y, radius (y-x.center) ≤ 4*x.last F.ratio.val → y ∈ Atlas.openDomain z w

theorem Portal.chart (hp : Portal F g z w q n j d K s) (hu : SpanAt F q u i)
    (hi : i ≤ n) (hz : ‖z‖ = 1)
    (hy : radius (y-u.1) ≤ 9*u.2.val) : y ∈ Atlas.openDomain z w := by
  have hh := mul_le_mul_of_nonneg_left (hu.high hi) (Atlas.unit_pos q.1).le
  rw [mul_left_comm,← hp.last] at hh
  have hf := Graph.final_pos (g := g) F.ratio_ge j
  have hb := mul_le_mul_of_nonneg_right hp.safe hf.le
  have hl := hp.left
  have hr := hp.right
  rw [hp.point,Graph.chart_pole hz] at hl
  rw [hp.point] at hr
  rw [hu.center] at hy
  have hc := mul_le_mul_of_nonneg_left hy (Atlas.unit_pos q.1).le
  rw [mul_left_comm] at hc
  have hu' := mul_pos (Atlas.unit_pos q.1) u.2.property
  have hx := Graph.nearby hz (by positivity) (by linarith only [hh,hb,hl,hu']) hc
  intro hy'
  rw [hy',dist_comm] at hx
  linarith only [hh,hb,hr,hx,hu']

theorem Portal.available (hp : Portal F g z w q n j d K s) (hu : SpanAt F q u i)
    (hi : i ≤ n) (h : Fit F) (hz : ‖z‖ = 1) (hx : InteriorAt F g z K u x₀) :
    Available F z w x₀ := by
  intro y hy
  exact hp.chart hu hi hz ((Mobius.radius_sub_le y x₀.center u.1).trans
    ((add_comm _ _).trans_le ((add_le_add le_rfl (hy.trans
      (mul_le_mul_of_nonneg_right (by linarith only [h.protect]) (x₀.last_pos F.ratio_ge).le))).trans
        hx.2)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
