module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Region.Support

/-! Substitute independently recorded supports into two separated unions without charging either support again. -/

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

namespace Located

variable (h : Located m u r δ D v X) (k : Located m u r δ U w Y)
    (d : RoomFor r v w b X Y Z)

include h k d in
theorem gap (i : ι) (j : σ) (x : Site) (hx : x ∈ (D i).sites)
    (y : Site) (hy : y ∈ (U j).sites) :
    (D i).radius m u r δ + (U j).radius m u r δ ≤
      ‖(D i).center m r x - (U j).center m r y‖ := by
  obtain ⟨a,ha,hx⟩ := h.inside i x hx
  obtain ⟨c,hc,hy⟩ := k.inside j y hy
  have ht := (dist_triangle (r • embed a) ((D i).center m r x) (r • embed c)).trans
    (add_le_add_right (dist_triangle ((D i).center m r x) ((U j).center m r y) (r • embed c)) _)
  rw [dist_comm (r • embed a) ((D i).center m r x)] at ht
  simp only [dist_eq_norm] at ht
  linarith only [ht,hx,hy,d.gap a ha c hc]

include h k d in
theorem sum : Located m u r δ (Sum.elim D U) b Z := by
  constructor
  · rintro (i|i) x hx
    · obtain ⟨y,hy,he⟩ := h.inside i x hx
      exact ⟨y,d.fst hy,he.trans d.left⟩
    obtain ⟨y,hy,he⟩ := k.inside i x hx
    exact ⟨y,d.snd hy,he.trans d.right⟩
  rintro (i|i) (j|j) hij x hx y hy
  · exact h.apart i j (fun e => hij (congrArg Sum.inl e)) x hx y hy
  · exact h.gap k d i j x hx y hy
  · rw [add_comm,norm_sub_rev]
    exact h.gap k d j i y hy x hx
  exact k.apart i j (fun e => hij (congrArg Sum.inr e)) x hx y hy

end Located

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
