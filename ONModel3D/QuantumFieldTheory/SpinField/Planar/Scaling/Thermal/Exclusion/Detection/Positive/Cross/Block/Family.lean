module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Core

/-! A single unit-disk core and a single Gibbs realization rule
supply all of the positive charge experiments on the same meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter
open Selection.Threshold (Fiber)
open Mixing (Order RegularHeat)
open Signed (Label Sector)
open Delete.Exterior (Motion System)
open Cross.Ratio (frame)

variable {ι Γ : Type*} [AddCommGroup Γ] {u : Ultrafilter ι} {N : ι → ℕ}
  {P : Fiber} [CompleteSpace P.E] {A : Frame P (u : Filter ι)}
  {G : Motion P} {Ω : P.E} {χ : P.Charge} {J : ℕ} {B : ℝ}
  {R : Requirement P (u : Filter ι) N} {U : Set (P.E →L[ℝ] P.E)}

theorem realize (H : Sector P Γ) (h : System A G N J B)
    (hn : Tendsto N (u : Filter ι) atTop) (hh : RegularHeat P) (ht : Current.BoundedTwist)
    (ho : ∀ k, Order P (H.charge k)) (he : ∀ k, H.adjoint k = H.charge (opposite k))
    (hc : ∀ k, G.Charge (H.charge k) (H.adjoint k))
    (hu : ∀ k, terminal (H.charge k) (G.terminal 1) = P.ground (H.charge k))
    (hΩ : Ω ∈ P.magnetic) (hs : ∀ Y ∈ U, ∀ a, (angle H h.positive ho).select a Y ∈ U)
    (hr : ∀ X, OnDisk P U X → Model.Column A G Ω χ R hn X)
    (hd : ∀ k, P.ground (H.charge k) ∈ (Submodule.span ℝ (core G Ω U)).topologicalClosure) :
    Nonempty (H.Family (frame A G) (fun _ => R)) :=
  Model.realize H h hn hh ht ho hc hu hd
    (fun k _ hv => prepare H h.positive ho he hc hΩ hs hr k hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
