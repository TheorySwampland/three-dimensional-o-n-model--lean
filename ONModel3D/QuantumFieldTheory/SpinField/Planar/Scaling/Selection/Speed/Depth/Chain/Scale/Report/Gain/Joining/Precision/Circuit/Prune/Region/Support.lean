module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Slots

/-! The physical support of each old slot is a finite family of balls in its original coordinates, with the recorded number of contractions. -/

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

def Route.sites (d : Route) : Finset Site :=
  match d.kind with
  | .old => ∅
  | .group X => X
  | .letter x => {x}

def Route.width (u r δ : ℝ) (d : Route) :=
  match d.kind with
  | .letter _ => r*u
  | _ => r*(1/2+δ)

def Route.center (m : ℕ) (r : ℝ) (d : Route) (x : Site) : Point 2 :=
  (Display.step m d.depth).val • (r • embed x)

def Route.radius (m : ℕ) (u r δ : ℝ) (d : Route) :=
  (Display.step m d.depth).val * d.width u r δ

structure Located (m : ℕ) (u r δ : ℝ) (D : ι → Route) (v : ℝ) (B : Finset Site) : Prop where
  inside : ∀ i, ∀ x ∈ (D i).sites, ∃ y ∈ B,
    ‖(D i).center m r x - r • embed y‖ + (D i).radius m u r δ ≤ v
  apart : ∀ i j, i ≠ j → ∀ x ∈ (D i).sites, ∀ y ∈ (D j).sites,
    (D i).radius m u r δ + (D j).radius m u r δ ≤
      ‖(D i).center m r x - (D j).center m r y‖

abbrev Region (_ : Cluster.Scheme F u r H δ m n) (D : ι → Route) (B : Finset Site) :=
  Located m u r δ D (r*(1/2+δ)) B

theorem Located.map (h : Located m u r δ D v B) {f : σ → ι}
    (hf : Function.Injective f) (he : ∀ i, U i = D (f i)) : Located m u r δ U v B := by
  refine ⟨fun i => ?_,fun i j hi => ?_⟩
  · rw [he]
    exact h.inside _
  rw [he,he]
  exact h.apart _ _ (hf.ne hi)

theorem Region.blank [IsEmpty ι] (D : ι → Route) : Region g D ∅ :=
  ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
