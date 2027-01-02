module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Source

/-! For the very same realization of all letters, the untouched background on the outer domain is the product of the inner untouched letters and the ordered idle letters outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered Sample)
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Layout)
open Slot (scale)
open Precision.Circuit.Exterior (act_one)

variable {H δ : ℝ} {m n ℓ : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Parent.Length F u (scale F ℓ).val δ)
    (hs : (scale F ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "v₀" => Subtype.val (scale F ℓ) * (1/2+δ)
set_option maxHeartbeats 1100000

variable {T : Finset Site}

theorem left_over (hX : X ⊆ T) (hZ : Z ⊆ X) :
    T \ Z = (X \ Z) ∪ (T \ X) := by
  ext i
  simp only [mem_sdiff,mem_union]
  constructor
  · rintro ⟨ht,hz⟩
    by_cases hx : i ∈ X
    · exact Or.inl ⟨hx,hz⟩
    exact Or.inr ⟨ht,hx⟩
  rintro (⟨hx,hz⟩|⟨ht,hx⟩)
  · exact ⟨hX hx,hz⟩
  exact ⟨ht,fun h => hx (hZ h)⟩

theorem cut_rest (η : Wide) (hX : X ⊆ T) (hZ : Z ⊆ X)
    (k : RoomFor (r₀) ((r₀)/2) ((r₀)*u) ((r₀)/2) (X \ Z) (T \ X) (T \ Z))
    (x : Input F u (v₀) (r₀) B) :
    Same η (restGraph g hs η (T \ Z) x)
      (k.glue η (restGraph g hs η (X \ Z) x) (Action.idle g l η (T \ X) x)) := by
  have hd : Disjoint ((X \ Z).image Port.letter) ((T \ X).image Port.letter) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨z',hz',he⟩ := mem_image.mp hj
    exact (mem_sdiff.mp hz').2 ((Port.letter.inj he).symm ▸ (mem_sdiff.mp hz).1)
  have h := (render_rest (B := B) g hs η (X \ Z)).glue
    (Action.render_idle g l η (T \ X)) hd k
  rw [← image_union,← left_over hX hZ] at h
  exact compare (render_rest g hs η (T \ Z)) h x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
