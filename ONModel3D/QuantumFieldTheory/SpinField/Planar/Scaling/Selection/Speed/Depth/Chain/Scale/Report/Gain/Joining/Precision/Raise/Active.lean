module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Append

/-! Place all occupied child supports at their undisturbed locations and original prices. -/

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

def occupied : Layout F (v) (v) r r (Cluster.site h) (support D) where
  center _ := 0
  scale _ := ⟨1,one_pos⟩
  small _ := le_rfl
  period _ := ⟨0,(zpow_zero _).symm⟩
  inside i x hx := by
    refine ⟨x,mem_biUnion.mpr ⟨_,(h.enumerate i).property,hx⟩,?_⟩
    simp
  apart i j hij x hx y hy := by
    have hn : Cluster.site h i ≠ Cluster.site h j :=
      fun he => hij (h.enumerate.injective (Subtype.ext he))
    have he := h.apart _ (h.enumerate i).property _ (h.enumerate j).property hn _ hx _ hy
    change (1:ℝ) * (r*(1/2+δ)) + (1:ℝ) * (r*(1/2+δ)) ≤
      ‖(1:ℝ) • (r • embed x) + 0 - ((1:ℝ) • (r • embed y) + 0)‖
    simp only [one_mul,one_smul,add_zero]
    rw [← smul_sub,← map_sub,norm_smul_of_nonneg g.geometry.step.le,embed_norm]
    exact (add_le_add g.room g.room).trans (by
      rw [← two_mul]
      exact g.geometry.margin.trans (mul_le_mul_of_nonneg_left he.le g.geometry.step.le))

theorem occupied_cost : (occupied g h).cost η.val = Real.exp η.val := by
  simp [Layout.cost,occupied]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
