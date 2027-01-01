module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Collect
import Mathlib.Tactic.Linarith

/-! At an isolated input the entire replacement sphere is separated from every other placed fine graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Scaling.Selection.Letter.Period.Magnetic.Placement (stack translate)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid stack_mem)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Shield.Final.Frozen (returnAt at_anchor adapt rows)
open Mark.Tree (nodes mem_nodes)
open Turn.Draw (Choice choices mem_choices assemble)

variable (g : Scheme F u r H δ m a) (w : ∀ X, Fiber F u r X)
    (h : Packet H D) (hT : Packet H T) (c : Choice m H S T)

local notation "Id₀" => (ContinuousLinearMap.id ℝ (Mass F u))

open QFTInfra.Foundation (radius)
open Acceleration.Register (fine)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant act Clear)
open Slot (scale)

def frame (F : Frame κ) (r : ℝ) (a m : ℕ) (i : Site) : Flow.Sphere :=
  (fine m r i,scale F a)

theorem leg (hX : X ∈ D) {b : Item} (hb : b ∈ nodes (piece a m H D (w X)))
    (g : Scheme F u r H δ m a) (h : Packet H D) :
    ∃ z ∈ X, ‖b.center - fine m r z‖ + F.protect * b.last F.ratio.val < r*δ := by
  obtain ⟨j,hj⟩ := h.enumerate.surjective ⟨X,hX⟩
  have he : site h j = X := congrArg Subtype.val hj
  subst X
  let L := Cluster.layout g h
  let t := fun i => input m H D (w (site h i))
  change b ∈ nodes (L.family t j) at hb
  obtain ⟨k,rfl⟩ := mem_nodes.mp hb
  obtain ⟨x,hx,hk⟩ := L.leg t j k
  obtain ⟨z,hz,he⟩ := Register.position_eq (h.connected _ hX) hx F a r
  change L.atSite j x = _ at he
  rw [he] at hk
  exact ⟨z,hz,hk.trans_le (Register.radius_le g.geometry g.narrow D (site h j))⟩

theorem cleared (hu : 1/3 ≤ u) (hi : Isolated m H D {i}) (hX : X ∈ D)
    (hne : X ≠ {i}) {b : Item} (hb : b ∈ nodes (piece a m H D (w X)))
    (g : Scheme F u r H δ m a) (h : Packet H D) :
    Clear F (frame F r a m i) b := by
  obtain ⟨z,hz,hl⟩ := leg w hX hb g h
  have hh := g.geometry.spare (hi.2 X hX hne.symm i (mem_singleton_self i) z hz)
  have hc : (scale F a).val ≤ r*δ := by
    linarith only [g.narrow,mul_le_mul_of_nonneg_left hu (scale F a).property.le,
      mul_pos g.geometry.step g.geometry.slack]
  have ht := dist_triangle (fine m r i) b.center (fine m r z)
  rw [dist_comm (fine m r i) b.center] at ht
  simp only [dist_eq_norm] at ht
  left
  change (scale F a).val + _ < QFTInfra.Foundation.radius (b.center - fine m r i)
  exact lt_of_lt_of_le (by linarith only [hl,hh,hc,ht])
    (Current.Multiple.norm_le_radius _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
