module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Legal
import Mathlib.Tactic.Linarith

/-! The original printed endpoints of a chain occupy a fixed
physical neighborhood of its center. This bound also controls
the pole test for internal cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

namespace Graph

variable {g : Graph} {A B D : ℝ} {w z : Atlas.Space} {i j : Fin g.word.1}

local notation "rad" => QFTInfra.Foundation.radius

def Allows (g : Graph) (B : ℝ) (i : Fin g.word.1) (z : Atlas.Space) :=
  ∀ y, rad (y-(g.word.2 i).center) ≤ 4*(g.word.2 i).last B →
    y ∈ Atlas.openDomain (g.pole i) z

theorem Internal.distance (h : g.Internal D B) (hd : 16 ≤ D) (hb : 1 ≤ B)
    (i : Fin g.word.1) {y : Point 2}
    (hy : rad (y-(g.word.2 i).center) ≤ 4*(g.word.2 i).last B) :
    dist (Atlas.chart (g.pole i) y) (g.point i) ≤ 8 * g.finalScale B i := by
  have hi := h i
  rw [point,chart_pole (g.unit i)] at hi
  have hx : 4 * g.finalScale B i ≤ Real.sqrt (Atlas.unit (g.word.2 i).center) := by
    linarith only [hi,mul_le_mul_of_nonneg_right hd (final_pos (g := g) hb i).le,
      final_pos (g := g) hb i]
  have he := mul_le_mul_of_nonneg_left hy (Atlas.unit_pos (g.word.2 i).center).le
  rw [mul_left_comm (Atlas.unit _)] at he
  have hp := final_pos (g := g) hb i
  exact (nearby (g.unit i) (by positivity) hx he).trans_eq (by ring)

theorem Internal.allows (h : g.Internal D B) (hd : 16 ≤ D) (hb : 1 ≤ B)
    (hz : 8*g.finalScale B i < dist (g.point i) (-z)) : g.Allows B i z := by
  intro y hy he
  have ht := h.distance hd hb i hy
  rw [he,dist_comm] at ht
  exact hz.not_ge ht

theorem Clearance.allows (hc : g.Clearance (D/2) B w) (h : g.Internal D B)
    (hd : 32 ≤ D) (hb : 1 ≤ B) (i : Fin g.word.1) : g.Allows B i w :=
  h.allows (by linarith only [hd]) hb ((mul_lt_mul_of_pos_right
    (show 8 < D/2 by linarith only [hd]) (final_pos hb i)).trans_le (hc i))

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
