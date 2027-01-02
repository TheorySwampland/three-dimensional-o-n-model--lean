module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Region.Layer

/-! A common change of scale preserves every pairwise separation and moves the original balls inside the larger recorded support. -/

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

local notation "λ₀" => ((Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)⁻¹)

theorem Route.center_next (m : ℕ) (r : ℝ) (a : Route) (x : Site) :
    a.next.center m r x = ((Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)⁻¹) • a.center m r x := by
  simp only [Route.center,Route.next,Display.step,pow_succ',smul_smul,mul_assoc]

theorem Route.radius_next (m : ℕ) (u r δ : ℝ) (a : Route) :
    a.next.radius m u r δ = ((Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)⁻¹) * a.radius m u r δ := by
  change ((Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)⁻¹)^(a.depth+1) * a.width u r δ = _
  rw [pow_succ',mul_assoc]
  rfl

theorem Region.move (hx : Rebase.Inside m r δ X Y) (h : Region g D X) :
    Region g (fun i => (D i).next) Y := by
  have hs : 0 ≤ λ₀ := (inv_pos.mpr (Register.width_real m)).le
  constructor
  · intro i x hi
    obtain ⟨b,hb,h₁⟩ := h.inside i x hi
    obtain ⟨c,hc,h₂⟩ := hx b hb
    refine ⟨c,hc,?_⟩
    rw [Route.center_next,Route.radius_next]
    have he := mul_le_mul_of_nonneg_left h₁ hs
    rw [mul_add,← norm_smul_of_nonneg hs,smul_sub] at he
    unfold Register.fine at h₂
    linarith only [he,h₂,norm_sub_le_norm_sub_add_norm_sub
      (λ₀ • (D i).center m r x) (λ₀ • r • embed b) (r • embed c)]
  intro i j hij x hx y hy
  rw [Route.radius_next,Route.radius_next,Route.center_next,Route.center_next,
    ← smul_sub,norm_smul_of_nonneg hs,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.apart i j hij x hx y hy) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
