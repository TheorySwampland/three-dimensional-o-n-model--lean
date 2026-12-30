module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Vector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Transfer.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! The initial reader, its affine perturbations and their updates
are supported in a half-cell. Each individual letter mass is a local
field observable in the common radius-two ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Annulus (Local region)
open Selection.Letter.Packet.Sensor (step)
open Recovery.Letter.Restart.Symmetry (Group3 bits site)
open Recovery.Smooth.Exterior (core information)
open Planar.Recovery.Strong.Magnetic (info)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Letter

variable {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A} {P : Reader A}
    {m : ℕ} {K : Channel (width m) A}

structure Cell (φ : Group3 →* Equiv.Perm A) (P : Reader A) : Prop where
  inside : Inside P (1/2)
  covariant : Letter.Packet.Field.Symmetry.Covariant φ P

theorem Cell.finite (h : FiniteReadout φ P) : Cell φ P := by
  refine ⟨Letter.Packet.Field.Transfer.Windowed.tight h.1,?_⟩
  intro g ω i b
  have hv := h.2 g (ω.comp (Reference.translate (site g.1 i))) b
  rw [Letter.Packet.Field.Symmetry.commute] at hv
  exact hv

theorem Cell.rebased (h : Cell φ P) (Q : FieldLaw 2) (c : Spacing) :
    Cell φ (rebase Q c P) := by
  refine ⟨h.inside.rebase Q c,?_⟩
  intro g ω i b
  rw [rebase_read,rebase_read,← scale_action]
  exact h.covariant g _ i b

theorem full_margin (hc : Meet.Mixing.Interior K) : Margin K (1/2) := by
  intro x y h
  refine congrArg K.rule (funext fun i => h i ?_)
  have hi : i.val ∈ box m := by
    rw [box_mem_iff]
    intro j
    have hd := hc _ i.property j
    unfold width at hd
    push_cast at hd
    constructor <;> linarith only [hd,le_abs_self (i.val j),neg_le_abs (i.val j)]
  unfold width
  push_cast
  linarith only [Critical.mem_box_norm.mp hi]

theorem Cell.update (h : Cell φ P) (hc : Meet.Mixing.Interior K)
    (hk : Letter.Packet.Field.Symmetry.Compatible φ K) (Δ : ℝ) :
    Cell φ (step Δ K P) :=
  ⟨(full_margin hc).step h.inside Δ,h.covariant.step hc hk Δ⟩

theorem Cell.mass (h : Cell φ P) (b : A) : Local ball (fun ω => (P.law ω).mass b) := by
  refine ⟨?_,1,fun ω => (abs_of_pos ((P.law ω).positive b)).trans_le ((P.law ω).le_one b)⟩
  suffices hm : information (core (1/2)) ≤ info (region ball) from (h.inside b).mono hm le_rfl
  let _ : MeasurableSpace (Field 2) := info (region ball)
  apply Measurable.comap_le
  refine Measurable.of_eval fun g => ?_
  have hs : tsupport ⇑g.val ⊆ Metric.closedBall 0 (1/2) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra hy'
    exact hy (g.property y hy')
  have hc : HasCompactSupport ⇑g.val :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs
  refine Planar.Recovery.Strong.Magnetic.evaluate hc (hs.trans fun y hy => ?_)
  rw [Metric.mem_closedBall,dist_zero_right] at hy
  change Critical.Interaction.radius y < 2
  exact (Collision.Ring.radius_le_two_norm _).trans_lt (by linarith only [hy])

theorem Cell.local_marker {W : Reader (A × Tag.Bits)} (h : Cell (bits φ) W) (i : Fin 2) :
    Local ball (marker W i) :=
  ⟨Finset.measurable_sum _ fun b _ => (h.mass b).inside.mul_const _,1,marker_le W i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
