module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Sheet

/-! The paid labelled insertion supplies both the restricted start and its limit from the same sitewise vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Filter Finset Network Network.Flow Acceleration
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Seed (Bare Rows Small along)
open Precision.Seed.Bare (Rooted)
open Precision.Count (Connected)
open scoped Classical Topology

variable {κ A V : Type} [Fintype A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {u r H δ K K₁ K₂ C L q t : ℝ} {η θ : Wide} {m a : ℕ}
    (g : Cluster.Scheme F u r H δ m a)
    (I : Rooted F (r*(1/2+δ)) r H η θ K)
    (S : Start.Source F (r*(1/2+δ)) r θ (Sheet Site V))
    {J : A → V →L[ℝ] Space F (r/2) r {0}}
    {U W : A → Space F (r/2) r {0}}
    {D : Finset (Finset Site)} {v : Sheet Site V} {B : Bundle.Activity F u r}

local notation "L₀" => Precision.Seed.allowance θ (K₁+K₂)
local notation "K₀" => Start.factor (Rooted.ceiling θ K C L₀) (θ.val-η.val)
local notation "b₀" => I.entries C L₀ S J U W t

theorem rooted_start (hr : Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hs : Precision.Seed.Small A K₀ (max 1 L) (Real.log (q^2)) t) (hv : ‖v‖ ≤ L*‖t‖)
    (hi : ∀ X ∈ D, ∀ hx, Bundle.view F u r (q^2) X B =
      Bundle.extend F r g.room X (((I.paid C L₀ X hx).unmarked.recipe S).series.sum (t,v))) :
    StartAt g q (Precision.Seed.budget A K₀ (max 1 L) * ‖t‖) D B (b₀ v) := by
  have hp := Rooted.reserve θ K C L₀
  constructor
  · intro X hX hx
    have he := Precision.Seed.activity_sum (I.paid C L₀ X hx) hx.1 hp hr hs hv
      (I.paid_located C L₀ hx)
    exact (hi X hX hx).trans (congrArg (Bundle.extend F r g.room X) he.symm)
  exact fun X _ hx => Precision.Seed.activity_bound (I.paid C L₀ X hx) hx.1 hp hr hs hv

theorem rooted_limit {ι : Type} {f : Filter ι} {v' : ι → Sheet Site V}
    (hr : Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hs : Precision.Seed.Small A K₀ (max 1 L) (Real.log (q^2)) t)
    (hv : ∀ x, Tendsto (fun j => v' j x) f (𝓝 (v x))) (hu : ∀ᶠ j in f, ‖v' j‖ ≤ L*‖t‖)
    (X : Finset Site) (hx : Connected H X) :
    Tendsto (fun j => b₀ (v' j) X hx) f (𝓝 (b₀ v X hx)) :=
  sheet_limit (I.paid C L₀ X hx) hx.1 (Rooted.reserve θ K C L₀) hr hs (fun x _ => hv x) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
