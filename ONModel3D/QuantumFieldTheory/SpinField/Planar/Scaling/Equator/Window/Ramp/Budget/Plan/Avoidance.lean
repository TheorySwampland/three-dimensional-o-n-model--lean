module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convert the bridge occupation count to the avoidance estimate
for the actual stopped grid. The public draw is finite and common to
all endpoint pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : State} {R : ℕ} {N η : ℝ} (t : Grid ν R N)
    {D J Λ : Finset Site} {c : Site} {m K : ℕ} (g : Gap c R D)

theorem chosen (hw : 1 / g.width ≤ N^t.β) (ω : t.Ω (t.U g J)) :
    t.A (t.U g J) ω ⊆ t.W g J :=
  Geometry.subset t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
    t.size.block_fits _ ω

theorem distance (x : Site) (hx : x ∈ t.W g J) (y : Site) (hy : y ∈ J ∪ g.P) :
    3 * (N^(-(4*t.β)) * R) ≤ ‖x-y‖ :=
  t.size.clearance.2.2.2.trans (Geometry.region_distance hx hy)

theorem count (T : Finset (Site × Site)) (ht : T.card ≤ m) (hl : (m:ℝ)+343 ≤ N)
    (he : J = T.biUnion rect) (ω : t.Ω (t.U g J)) :
    ∃ S : Finset (Site × Site),
      J ∪ t.A (t.U g J) ω = S.biUnion rect ∧ (S.card : ℝ) ≤ N^4 := by
  subst J
  exact Geometry.count t.size.positive t.size.side_pos t.size.block_le t.ratio.le
    hl (Geometry.core_cover g _ _) T ht _ ω

theorem avoid {P : Finset Site} (G : Gap c R P)
    (hv : move c (box (2*R)) ⊆ Λ)
    (he : Real.exp (-(N^(epsilon t.α-2*η) / (2:ℝ)^31)) ≤ 1/N^K)
    (hc : Geometry.Crosses ν G J (t.V (t.U g J)) Λ t.r
      (Bridge.Mesh.threshold ν t.r N η) (1/N^K)) :
    Bridge.Mean ν (t.law (t.U g J)) G.left.band G.right.band
      (fun ω => J ∪ t.A (t.U g J) ω) Λ R (2/N^K) := by
  refine t.size.avoid t.resolution.growth.free G Geometry.allowed_subset hv ?_ he hc
  rw [δ,d,Bridge.Mesh.threshold,show ∀ u v w : ℝ, 3-(u+v)+(v-2*w) = 3-u-2*w by
    intro u v w; ring]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
