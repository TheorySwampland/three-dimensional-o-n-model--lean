module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common

/-! A labelled initial layer has one family of measures. Its sum, price
and action under translations all refer to that family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow Acceleration
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space displace)
open Acceleration.Start (Source)
open Precision.Count (Connected)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r δ H K : ℝ} {η θ : Wide}

structure Labelled (A : Type) [Fintype A] (room : r*(1/2+δ) ≤ u) (H q α R : ℝ)
    (y : Bundle.Activity F u r)
    (f : ∀ X, Connected H X → Activity A (Space F (r*(1/2+δ)) r X) X) : Prop where
  total : ∀ X hx, Bundle.view F u r q X y = Bundle.extend F r room X (∑ c, f X hx c)
  price : ∀ X hx, Activity.size (f X hx) * Real.exp (α * (X.card-1 : ℕ)) ≤ R
  move : ∀ {z X Y} (e : Register.shift z X = Y) (hx : Connected H X) (hy : Connected H Y)
    (c : ↥X → A) (c' : ↥Y → A), (∀ i : ↥X, ∀ j : ↥Y, j.val = z+i.val → c' j = c i) →
    f Y hy c' = displace e (f X hx c)

namespace Bare.Rooted

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Rooted F (r*(1/2+δ)) r H η θ K) (C L : ℝ)
    (S : Source F (r*(1/2+δ)) r θ (Sheet Site V))
    (J : A → V →L[ℝ] Space F (r/2) r {0}) (U W : A → Space F (r/2) r {0})
    (t : ℝ) (v : Sheet Site V)

def entries (X : Finset Site) (hx : Connected H X) :=
  activity (I.paid C L X hx) S (along J) (fun _ => U) (fun _ => W) t v

omit [Fintype A] in
theorem entries_slide (hv : ∀ x, v x = v 0)
    {z : Site} {X Y : Finset Site} (e : Register.shift z X = Y)
    (hx : Connected H X) (hy : Connected H Y) (c : ↥X → A) (c' : ↥Y → A)
    (hc : ∀ i : ↥X, ∀ j : ↥Y, j.val = z+i.val → c' j = c i) :
    I.entries C L S J U W t v Y hy c' = displace e (I.entries C L S J U W t v X hx c) := by
  have h : Covariant e (I.paid C L X hx) (I.paid C L Y hy) := I.covariant e hx hy
  exact h.activity_slide S (along J) (fun _ => U) (fun _ => W) t v (along_shift J hv z)
    (fun _ _ => rfl) (fun _ _ => rfl) hc

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
