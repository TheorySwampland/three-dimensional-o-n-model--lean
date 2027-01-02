module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Graph

/-! Every physical point is strictly inside its compressed birth ball, and the nodes of different charged slots are disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial.Place (act compose Valid)
open Recovery.Seed (act_compose)
open Support (Fiber)
open Slot (Local)
open Mark.Tree (nodes mem_nodes)
open Critical (Spacing)
open Display (step spacing frame Window)
open Circuit.Action (Port)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ ι : Type} {F G : Frame κ} {u r H δ w : ℝ} {m n : ℕ}
    (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ)
    (s : Spacing) (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (a : Route) (z : Atom F u (r*(1/2+δ)) r a)
    {B : Finset Site} {D : ι → Route}

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1150000
local notation "L₀" => lens g s a
local notation "W₀" => word a z
local notation "q₀" => ((0,s) : Sphere)
local notation "S₀" => slot g s pole hz a z
local notation "s₁" => s.val
open QFTInfra.Foundation (Point)

theorem ball (j : Fin (S₀).word.1) :
    ∃ i ∈ a.sites,
      ‖((S₀).word.2 j).center - s.val • a.center m r i‖ +
        F.protect * ((S₀).word.2 j).last F.ratio.val < s.val * a.radius m u r δ := by
  let p := (S₀).word.2 j
  have hp : p ∈ nodes (S₀).word := mem_nodes.mpr ⟨j,rfl⟩
  rw [nodes_slot] at hp
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hp
  obtain ⟨i,hi,h⟩ := spot_inside g a z hb
  refine ⟨i,hi,?_⟩
  change ‖p.center - s.val • a.center m r i‖ +
    F.protect * p.last F.ratio.val < _
  rw [← hb',Initial.Place.center,Initial.Place.last]
  change ‖s.val • b.center + 0 - s.val • a.center m r i‖ +
    F.protect * (s.val * b.last F.ratio.val) < _
  rw [add_zero,← smul_sub,norm_smul_of_nonneg s.property.le,mul_left_comm F.protect,← mul_add]
  exact mul_lt_mul_of_pos_left h s.property

theorem disjoint (h : Region g D B) {i j : ι} (hij : i ≠ j)
    (x : Atom F u (v₀) r (D i)) (y : Atom F u (v₀) r (D j)) :
    Disjoint (nodes (slot g s pole hz (D i) x).word)
      (nodes (slot g s pole hz (D j) y).word) := by
  rw [nodes_slot,nodes_slot]
  refine disjoint_left.mpr fun b hx hy => ?_
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
  obtain ⟨d,hd,he⟩ := mem_image.mp hy
  have hdc := Initial.Place.injective q₀ he
  subst d
  obtain ⟨p,hp,h₁⟩ := spot_inside g _ _ hc
  obtain ⟨q,hq,h₂⟩ := spot_inside g _ _ hd
  have hh := h.apart i j hij p hp q hq
  have ht := norm_sub_le_norm_sub_add_norm_sub ((D i).center m r p) c.center
    ((D j).center m r q)
  rw [norm_sub_rev _ c.center] at ht
  linarith only [h₁,h₂,hh,ht,mul_nonneg (zero_le_one.trans g.protect) (c.last_pos F.ratio_ge).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
