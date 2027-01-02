module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Region.Combine

/-! The true packet geometry separates the new components and the ordinary slots on the scale at which they enter. -/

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

def groupRows (he : Packet H E) (i : Fin E.card) : Route :=
  ⟨.group (site he i),0⟩

def letterRows (Y : Finset Site) (i : ↥Y) : Route := ⟨.letter i.val,0⟩

include g in
theorem group_region (he : Packet H E) :
    Located m u r δ (groupRows he) (v₀) (Register.support E) := by
  constructor
  · intro i x hx
    refine ⟨x,Register.subset_support (he.enumerate i).property hx,?_⟩
    simp [Route.radius,Route.center,Route.width,groupRows,Display.step]
  intro i j hij x hx y hy
  have hd := (Raise.occupied g he).apart i j hij x hx y hy
  simpa [Route.radius,Route.center,Route.width,groupRows,Display.step,Raise.occupied] using hd

include g in
theorem letter_region (Y : Finset Site) :
    Located m u r δ (letterRows Y) (r*u) Y := by
  constructor
  · intro i x hx
    obtain rfl := mem_singleton.mp hx
    refine ⟨i.val,i.property,?_⟩
    simp [Route.radius,Route.center,Route.width,letterRows,Display.step]
  intro i j hij x hx y hy
  obtain rfl := mem_singleton.mp hx
  obtain rfl := mem_singleton.mp hy
  have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
  have hp := mul_le_mul_of_nonneg_left
    ((show u+u ≤ 1 by linarith only [g.small]).trans (Start.spacing hne)) g.geometry.step.le
  simp only [Route.radius,Route.center,Route.width,letterRows,Display.step,pow_zero,
    one_mul,one_smul,← smul_sub,norm_smul_of_nonneg g.geometry.step.le,← mul_add]
  exact hp

include l in
theorem Region.grow (hB : B ⊆ X) (hd : E ∈ packets H (available H X B))
    (h : Region g D B) :
    Region g (rows D (mem_packets.mp hd).2 (Board.vacant X B E)) X := by
  have h₁ := h.sum (group_region g (mem_packets.mp hd).2)
    (Board.active_room g (Board.active_away hd))
  have h₂ := h₁.sum (letter_region g _) (Board.ready g l hB hd)
  refine h₂.map (Equiv.sumAssoc ι (Fin E.card) ↥(Board.vacant X B E)).symm.injective ?_
  rintro (i|i|i) <;> rfl

theorem Region.last (hd : E ∈ packets H (available H X B)) (h : Region g D B) :
    Region g (rows D (mem_packets.mp hd).2 ∅) (B ∪ Register.support E) := by
  have hr := h.sum (group_region g (mem_packets.mp hd).2)
    (Board.active_room g (Board.active_away hd))
  let j : Fin E.card ⊕ ↥(∅ : Finset Site) → Fin E.card :=
    Sum.elim id (fun i => (notMem_empty _ i.property).elim)
  have hj : Function.Injective j := by
    rintro (i|i) (k|k) he
    · exact congrArg Sum.inl he
    · exact (notMem_empty _ k.property).elim
    · exact (notMem_empty _ i.property).elim
    exact (notMem_empty _ i.property).elim
  refine hr.map (f := Sum.map id j) ?_ ?_
  · rintro (i|i) (k|k) he
    · exact congrArg Sum.inl (Sum.inl.inj he)
    · cases he
    · cases he
    exact congrArg Sum.inr (hj (Sum.inr.inj he))
  rintro (i|i|i)
  · rfl
  · rfl
  exact (notMem_empty _ i.property).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
