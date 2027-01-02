module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate.Product
import Mathlib.Tactic.Ring

/-! Conclude the two-sided scalar estimate after all native measures have been tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (union)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {r s B C D K : ℝ}
    {P Q R : Graph → Prop} {U V W : Graph → ℝ} {x y : Space M r}

theorem pair {f : Graph × Graph → ℝ} (h : Folded.Weight M r K f)
    (hx : Paid M r P U B x) (hy : Paid M r Q V C y)
    (hv : ∀ g, Q g → 0 ≤ V g) (hD : 0 ≤ D)
    (he : ∀ g, P g → ∀ t, Q t → |h.pair (atom M r g) (atom M r t)| ≤ D * (U g * V t)) :
    |h.pair x y| ≤ D * (B*C) := by
  rw [← mul_assoc]
  refine hy.test (h.pair x) (h.second x) _ (mul_nonneg hD hx.nonneg) ?_
  intro t ht
  rw [mul_right_comm]
  refine hx.test (h.pair.flip (atom M r t)) (h.first (atom M r t)) _
    (mul_nonneg hD (hv _ ht)) ?_
  intro g hg
  exact (he g hg t ht).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate
end
