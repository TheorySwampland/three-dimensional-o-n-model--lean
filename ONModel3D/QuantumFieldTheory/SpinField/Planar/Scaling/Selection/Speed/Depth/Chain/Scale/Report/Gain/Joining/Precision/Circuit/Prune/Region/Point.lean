module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Region.Support

/-! Every node of an activated diagram or an unmodified letter lies inside one of its own recorded balls. -/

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

theorem Route.letter_center (i : Site) (k : ℕ) :
    (Route.mk (.letter i) k).center m r i = (Display.frame g i k).1 := by
  change (Display.step m k).val • r • embed i = (r * (Display.step m k).val) • embed i
  rw [smul_smul,mul_comm]

theorem Route.letter_radius (i : Site) (k : ℕ) :
    (Route.mk (.letter i) k).radius m u r δ = (Display.spacing g k).val * u := by
  change (Display.step m k).val * (r*u) = r * (Display.step m k).val * u
  ring

theorem spot_inside (a : Route) (z : Atom F u (v₀) r a) {p : Item} (hp : p ∈ spot g a z) :
    ∃ i ∈ a.sites,
      ‖p.center - a.center m r i‖ + F.protect * p.last F.ratio.val < a.radius m u r δ := by
  rcases a with ⟨kind,k⟩
  cases kind with
  | old =>
    change Fiber F (v₀) r ∅ at z
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨i,_⟩ := mem_nodes.mp (show j ∈ nodes z.val from hj)
    obtain ⟨y,hy,_⟩ := z.property.2.2 i
    exact (notMem_empty y hy).elim
  | group X =>
    change Fiber F (v₀) r X at z
    rw [Display.group g X k z] at hp
    obtain ⟨b,hmem,rfl⟩ := mem_image.mp hp
    obtain ⟨j,rfl⟩ := mem_nodes.mp hmem
    obtain ⟨y,hy,he⟩ := z.property.2.2 j
    refine ⟨y,hy,?_⟩
    rw [Initial.Place.center,Initial.Place.last]
    change ‖(Display.step m k).val • (z.val.2 j).center + 0 - (Display.step m k).val • r • embed y‖ +
      F.protect * ((Display.step m k).val * (z.val.2 j).last F.ratio.val) < (Display.step m k).val * (v₀)
    rw [add_zero,← smul_sub,norm_smul_of_nonneg (Display.step m k).property.le,
      mul_left_comm F.protect,← mul_add]
    exact mul_lt_mul_of_pos_left he (Display.step m k).property
  | letter i =>
    change Slot.Local F u at z
    rw [Display.letter g i k z] at hp
    obtain ⟨b,hmem,rfl⟩ := mem_image.mp hp
    obtain ⟨j,rfl⟩ := mem_nodes.mp hmem
    refine ⟨i,mem_singleton_self i,?_⟩
    rw [Route.letter_center g,Route.letter_radius g,Initial.Place.center,Initial.Place.last,
      add_sub_cancel_right,norm_smul_of_nonneg (Display.frame g i k).2.property.le,
      mul_left_comm F.protect,← mul_add]
    exact mul_lt_mul_of_pos_left (z.property.2.2 j) (Display.spacing g k).property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
