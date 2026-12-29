module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Avoidance
import Mathlib.Tactic.Linarith

/-! # Public positions away from both test regions

The protected outer region can occupy the whole exterior of the
larger ball. Its separation follows from the radial clearance,
without reserving any extra sites in the public record.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window Equator.Window.Ramp Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {D J : Finset Site} {c : Site} {m : ℕ} (g : Gap c R D)

def U (g : Gap c R D) (J : Finset Site) := Geometry.core g J t.w
def W (g : Gap c R D) (J : Finset Site) := Geometry.region g J t.w

theorem chosen (hw : 1 / g.width ≤ N^t.β) (ω : t.Ω (t.U g J)) :
    t.A (t.U g J) ω ⊆ t.W g J :=
  Geometry.subset t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
    t.size.block_fits _ ω

theorem distance (x : Site) (hx : x ∈ t.W g J) (y : Site) (hy : y ∈ J ∪ g.P) :
    3 * (N^(-(4*t.β)) * R) ≤ ‖x-y‖ :=
  t.size.clearance.2.2.2.trans (Geometry.region_distance hx hy)

theorem distance_outer (hw : 1 / g.width ≤ N^t.β) (x : Site) (hx : x ∈ t.W g J)
    (y : Site) (hy : y ∈ g.Q) :
    3 * (N^(-(4*t.β)) * R) ≤ ‖x-y‖ := by
  have h₁ := (Bridge.in_ball (show 0 ≤ g.high from zero_le_one.trans
    (g.one.trans (g.first.le.trans g.second.le)))).mp
    (mem_sdiff.mp (Geometry.region_middle hx)).1
  have h₂ := lt_of_not_ge (mt (Bridge.in_ball (zero_le_one.trans (g.one.trans g.lt.le))).mpr
    (disjoint_left.mp g.outside hy))
  have he := dist_triangle y x c
  rw [dist_comm y x, dist_eq_norm x y] at he
  unfold Gap.high at h₁
  exact t.size.clearance.2.2.2.trans (by
    linarith only [h₁,h₂,he,t.size.width g.width_pos hw,Nat.cast_nonneg (α := ℝ) t.w])

theorem count (T : Finset (Site × Site)) (ht : T.card ≤ m) (hl : (m:ℝ)+343 ≤ N)
    (he : J = T.biUnion rect) (ω : t.Ω (t.U g J)) :
    ∃ S : Finset (Site × Site),
      J ∪ t.A (t.U g J) ω = S.biUnion rect ∧ (S.card : ℝ) ≤ N^4 := by
  subst J
  exact Geometry.count t.size.positive t.size.side_pos t.size.block_le t.ratio.le
    hl (Geometry.core_cover g _ _) T ht _ ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
