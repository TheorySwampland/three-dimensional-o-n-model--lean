module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Crop.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Layout

/-!
# Refreshing the marked subtable

The random heights enter the measurement channels, while the centers
only use the frame and the phase. Thus the very same injection and
short root remain valid for the whole height integral.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling QFTInfra.Foundation Mesh
open Mesh.Root (Nets Trim)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {n : ℕ} {h A M L d D c : ℝ}
    {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {x y : Point 2}
    {J : Type} {e : J ↪ Index N L} {i : J} {j : Index N L}
    {u : Test} {R : Local.Region u}

theorem U_marked_pos (N : Nets) (b : Bool) (w : Nets.Sample) (W : Grid.Window)
    (ν : Grid.Law) (z : Spacing → Spacing) (n : ℕ) (h L c : ℝ) (x y : Point 2)
    (η : Height.Label) :
    (Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h L c x y).pos =
      (Root.markedTable N b w W ν z n h L c x y).pos := by
  funext k
  rcases k with k|k
  · simp only [Root.markedTable, Probe.extend, Root.ordinary, Sum.elim_inl, N.point_replaceHeight]
  · rfl

theorem U_refresh_trim (hi : e i = j)
    (hc : ∀ t, radius ((Root.markedTable N b w W ν z n h L c x y).pos t -
      (Root.markedTable N b w W ν z n h L c x y).pos j) ≤ D → t ∈ Set.range e)
    (η : Height.Label) :
    let T := Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h L c x y
    Trim {T with root := j} (U e i T) e D := by
  intro T
  refine U_trim hi ?_
  unfold T
  rw [U_marked_pos]
  exact hc

theorem U_sheet [Fintype J] {r : ℕ}
    (hr : Room N b w L r) (W : Grid.Window) (ν : Grid.Law)
    (z : Spacing → Spacing) (n : ℕ) (h c : ℝ) (x y : Point 2)
    (e : J ↪ Index N L) (i : J) (η : Height.Label) :
    let T := Root.markedTable N b w W ν z n h L c x y
    let V := Root.markedTable N b (Nets.replaceHeight b w η) W ν z n h L c x y
    sheet N W ν r w b e T (Height.level N.k N.D η) = (U e i V).signal :=
  hr.sheet_eq W ν z n h c x y e η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
