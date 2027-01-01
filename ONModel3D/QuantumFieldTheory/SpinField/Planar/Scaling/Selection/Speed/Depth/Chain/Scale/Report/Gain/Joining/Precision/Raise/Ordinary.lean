module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Active

/-! Each untouched child uses its original stationary graph on the inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Register (support width_real)
open Critical (Spacing)
open Acceleration.Support (Layout)
variable (h : Packet H D)
local notation "v" => r*(1/2+δ)

variable (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)

def ordinary (B : Finset Site) : Layout F u (r*u) r r (fun _ : Fin B.card => {0}) B where
  center i := r • embed (B.equivFin.symm i).val
  scale _ := ⟨r,g.geometry.step⟩
  small _ := hr
  period _ := hp
  inside i x hx := by
    obtain rfl := mem_singleton.mp hx
    refine ⟨_,(B.equivFin.symm i).property,?_⟩
    simp
  apart i j hij x hx y hy := by
    obtain rfl := mem_singleton.mp hx
    obtain rfl := mem_singleton.mp hy
    have hh : (B.equivFin.symm i).val ≠ (B.equivFin.symm j).val :=
      fun he => hij (B.equivFin.symm.injective (Subtype.ext he))
    simp only [map_zero,smul_zero,zero_add]
    rw [← smul_sub,norm_smul_of_nonneg g.geometry.step.le,← mul_add]
    exact mul_le_mul_of_nonneg_left ((show u+u ≤ 1 by linarith only [g.small]).trans
      (Start.spacing hh)) g.geometry.step.le

def shrinkCost (F : Frame κ) (η : Wide) (r : ℝ) :=
  r ^ (-Letter.Period.Magnetic.Placement.loss F η.val)

theorem ordinary_cost (B : Finset Site) :
    (ordinary g hr hp B).cost η.val = Real.exp η.val * shrinkCost F η r ^ B.card := by
  simp [Layout.cost,ordinary,shrinkCost]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
