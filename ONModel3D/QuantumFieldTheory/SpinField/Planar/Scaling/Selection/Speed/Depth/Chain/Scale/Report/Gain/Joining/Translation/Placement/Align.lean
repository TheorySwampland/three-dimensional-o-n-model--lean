module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Address

/-! Change the local frame simultaneously in every test and every child offset along an actual address. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)


open Finset
variable {Φ : Point 2 → Point 2} {w : Point 2 → ℝ} {g : Index → SpinTest 2}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear spin site)
open Meet.Restart.Tagged.Omit (transform spatial internal)
variable {G C : Group3} {Ψ : Point 2 → Point 2} {v : Point 2 → ℝ}
    {q : Index → SpinTest 2} {x : Point 2}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (embed_site)
open Recovery.Letter.Restart (wide)
variable {m n k : ℕ} {y z : Site}

theorem turn_digit (C : Group3) (d : ↥(box m)) (i : Index) :
    turnIndex C (digit m d i) =
      digit m (Recovery.Letter.Restart.Symmetry.digit C.1 m d) (turnIndex C i) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  change spin C.2 (i.val ((width m:ℝ) • (point_linear C.1).symm x - embed d.val)) =
    spin C.2 (i.val ((point_linear C.1).symm ((width m:ℝ) • x - embed (site C.1 d.val))))
  rw [embed_site,← Recovery.Letter.Restart.Symmetry.point_linear_apply,
    map_sub (point_linear C.1).symm,map_smul (point_linear C.1).symm,
    LinearIsometryEquiv.symm_apply_apply]

theorem child_address (m n : ℕ) (z : Site) (d : ↥(box m)) (i : Index) :
    address m (n+1) (child m z d) i = address m n z (digit m d i) := by
  have he := Stress.Fixed.Construction.Mesh.Root.Block.mem_tile.mp (child_mem m z d)
  have ho : offset m (child m z d) = d := by
    refine Subtype.ext ?_
    change child m z d - width m • Stress.Fixed.Construction.Mesh.Root.Block.index 0 m (child m z d) =
      d.val
    rw [he,child,add_sub_cancel_left]
  rw [address,he,ho]

def Align (C : Group3) (m n : ℕ) (z y : Site) :=
  ∀ i, turnIndex C (address m n y i) = address m n z (turnIndex C i)

theorem Align.child_pair (h : Align C m n z y) (d : ↥(box m)) :
    Align C m (n+1) (child m z (Recovery.Letter.Restart.Symmetry.digit C.1 m d))
      (child m y d) := by
  intro i
  rw [child_address,child_address,h,turn_digit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
