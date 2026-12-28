module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control

/-! The two far labels range independently over the same region.
The sampling sets at the near end are fixed before either far label,
so their inner average may also be used to choose those labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry

open NonGaussian
open Collision (State)
open Collision.Fusion (A B)
open Collision.Fusion.Estimate (H)

def remote (R : ℕ) := (box (9*R)).filter fun x => 3 * (R : ℤ) ≤ x 0

theorem mem_remote {R : ℕ} {x : Site} :
    x ∈ remote R ↔ x ∈ box (9*R) ∧ 3 * (R : ℤ) ≤ x 0 := Finset.mem_filter

structure Patch (ν : State) (r R : ℕ) (δ K L : ℝ) (U V Y : Finset Site) : Prop where
  volU : δ * (r:ℝ)^3 ≤ U.card
  volV : δ * (r:ℝ)^3 ≤ V.card
  volY : δ * (r:ℝ)^3 ≤ Y.card
  left : U ⊆ box (5*r/2)
  right : V ⊆ box (r/4)
  near : Y ⊆ box (r/4)
  gap : ∀ u ∈ U, ∀ v ∈ V, (r:ℝ) ≤ dist v u
  upper : ∀ x ∈ remote R, ∀ z ∈ box (5*r/2), twoPoint ν (x-z) ≤ K * A ν R
  compare : ∀ x ∈ remote R, ∀ u ∈ U, ∀ y ∈ Y,
    twoPoint ν (x-y) ≤ K^2 * twoPoint ν (x-u)
  gain : ∀ v ∈ V, ∀ y ∈ Y,
    K^2 * (3 * NearLeg.factor + 1) * A ν r ≤ twoPoint ν (v-y)
  error : ∀ x ∈ remote R, ∀ v ∈ V, ∀ y ∈ Y,
    H ν y x v ≤ twoPoint ν (x-y) * (L * B ν r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Geometry
