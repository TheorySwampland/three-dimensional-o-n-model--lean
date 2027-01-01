module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Scale

/-! Use the true magnetic regions to locate every finite approximation. The extra buffer enlarges the interior and shrinks the excluded part of the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Finset Filter Reference MeasureTheory
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Local Strict window Fixed)
open Recovery.Strong.Magnetic (info info_le)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Layer.Band.Tree (extent width_extent)
open Meet.Mixing.Private (observe)
open Meet.Mixing (mean)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
local notation "LettersOn" => Chain.Scale.Report.Gain.Trace.Pattern
open scoped Classical

variable {m t n d k H N : ℕ} {u i : Site}

theorem inner_site (k : ℕ) (hi : Joining.Division.center (extent m n) i ∈ cube m t (H/4) u) :
    i ∈ expanded m k (t+1+(n+1)) (H/4) u :=
  window_le _ (Nat.le_add_right _ _) (center_mem.mp hi)

theorem outer_site (k : ℕ) (hi : Joining.Division.center (extent m n) i ∈ exterior m t H N u) :
    i ∈ remote m k (t+1+(n+1)) H N u := by
  refine mem_sdiff.mpr ⟨window_le _ (Nat.le_add_right _ _) (center_mem.mp hi.1),?_⟩
  exact fun h => hi.2 (center_mem.mpr (window_le _ (Nat.sub_le _ _) h))

theorem interior_subset (hm : 1 ≤ m) (hk : 1 ≤ k) (hH : 16*k ≤ H) (_hN : H ≤ N) :
    expanded m k n (H/4) u ⊆ canvas m (envelope H N u) n :=
  fits hm hk (by omega)

theorem exterior_subset (hm : 1 ≤ m) (hk : 1 ≤ k) (hH : 16*k ≤ H) :
    remote m k n H N u ⊆ canvas m (envelope H N u) n :=
  sdiff_subset.trans (fits hm hk (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
