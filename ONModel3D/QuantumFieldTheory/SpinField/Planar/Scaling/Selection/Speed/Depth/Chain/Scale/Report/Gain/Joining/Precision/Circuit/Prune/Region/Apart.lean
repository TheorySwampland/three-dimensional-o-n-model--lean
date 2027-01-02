module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Region.Point

/-! The recorded bounds give disjoint free slots even across levels and positive clearance from every paid diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Packet (packets mem_packets)
open Register (Packet)
open Cluster (site)
open Board (available RoomFor)
open Circuit.Action (Port)
open scoped Classical

variable {κ ι σ : Type} {F : Frame κ} {u r H δ v w b : ℝ} {m n : ℕ}
    {B X Y Z : Finset Site} {E : Finset (Finset Site)}
    (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ)
    {D : ι → Route} {U : σ → Route}

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 900000
open Letter.Period.Magnetic
open Initial.Place (act)
open Mark.Tree (nodes mem_nodes)
open Display (spacing frame step)
open Support (Fiber)
open Slot (Local)

variable {x y : Site}

theorem Route.from_letter (a : Route) (h : a.kind = .letter x) :
    a = ⟨.letter x,a.depth⟩ := by rw [← h]

theorem Region.position (h : Region g D B) {i : ι} (hi : (D i).kind = .letter x) :
    ∃ b ∈ B, ‖(Display.frame g x (D i).depth).1 - r • embed b‖ + (Display.spacing g (D i).depth).val*u ≤ v₀ := by
  have hh := h.inside i
  rw [(D i).from_letter hi] at hh
  obtain ⟨z,hz,he⟩ := hh x (mem_singleton_self x)
  rw [Route.letter_center g,Route.letter_radius g] at he
  exact ⟨z,hz,he⟩

theorem Region.separated (h : Region g D B) {i j : ι} (hij : i ≠ j)
    (hi : (D i).kind = .letter x) (hj : (D j).kind = .letter y) :
    (Display.spacing g (D i).depth).val*u + (Display.spacing g (D j).depth).val*u ≤
      ‖(Display.frame g x (D i).depth).1 - (Display.frame g y (D j).depth).1‖ := by
  have hh := h.apart i j hij
  rw [(D i).from_letter hi,(D j).from_letter hj] at hh
  have he := hh x (mem_singleton_self _) y (mem_singleton_self _)
  rw [Route.letter_center g,Route.letter_center g,
    Route.letter_radius g,Route.letter_radius g] at he
  exact he

theorem Region.away (h : Region g D B) {i j : ι} (hij : i ≠ j)
    (hi : (D i).kind = .letter x) (z : Atom F u (v₀) r (D j)) {p : Item}
    (hp : p ∈ spot g (D j) z) :
    (Display.spacing g (D i).depth).val*u + F.protect*p.last F.ratio.val <
      ‖p.center - (Display.frame g x (D i).depth).1‖ := by
  obtain ⟨y,hy,he⟩ := spot_inside g (D j) z hp
  have hh := h.apart j i hij.symm y hy
  rw [(D i).from_letter hi] at hh
  have hm := hh x (mem_singleton_self x)
  rw [Route.letter_center g,Route.letter_radius g] at hm
  have ht := norm_sub_le_norm_sub_add_norm_sub ((D j).center m r y) p.center
    (Display.frame g x (D i).depth).1
  rw [norm_sub_rev _ p.center] at ht
  linarith only [he,hm,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
