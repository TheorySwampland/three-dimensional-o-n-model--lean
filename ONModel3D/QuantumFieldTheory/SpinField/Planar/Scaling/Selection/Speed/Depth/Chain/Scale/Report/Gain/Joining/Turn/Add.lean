module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Label

/-! Linear combinations of equivalent local graphs and paired supports preserve equality on all normal observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

variable {x y z w : Mass F u} {a b : Support.Space F u r X} {c d : Support.Space F u r Y}

theorem Same.refl (x : Mass F u) : Same η x x := fun _ _ _ => rfl

theorem Same.symm (h : Same η x y) : Same η y x :=
  fun _ ht hp => (h _ ht hp).symm

theorem Same.trans (h : Same η x y) (h' : Same η y z) : Same η x z :=
  fun _ ht hp => (h _ ht hp).trans (h' _ ht hp)

theorem Same.smul (h : Same η x y) (s : ℝ) : Same η (s • x) (s • y) := by
  intro L ht hp
  rw [map_smul,map_smul,h L ht hp]

theorem Same.add (h : Same η x y) (h' : Same η z w) : Same η (x+z) (y+w) := by
  intro L ht hp
  rw [map_add,map_add,h L ht hp,h' L ht hp]

theorem Same.sub (h : Same η x y) (h' : Same η z w) : Same η (x-z) (y-w) := by
  intro L ht hp
  rw [map_sub,map_sub,h L ht hp,h' L ht hp]

theorem same_sum {I : Type*} {s : Finset I} {v z : I → Mass F u}
    (h : ∀ i ∈ s, Same η (v i) (z i)) : Same η (∑ i ∈ s, v i) (∑ i ∈ s, z i) := by
  intro L ht hp
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi L ht hp

theorem Paired.smul (h : Paired η g a c) (s : ℝ) : Paired η g (s • a) (s • c) := by
  intro L R hl hr hp
  rw [map_smul,map_smul,h L R hl hr hp]

theorem Paired.add (h : Paired η g a c) (h' : Paired η g b d) : Paired η g (a+b) (c+d) := by
  intro L R hl hr hp
  rw [map_add,map_add,h L R hl hr hp,h' L R hl hr hp]

theorem paired_zero : Paired η g (0 : Support.Space F u r X) (0 : Support.Space F u r Y) := by
  intro L R _ _ _
  rw [map_zero,map_zero]

theorem paired_sum {I : Type*} {s : Finset I}
    {v : I → Support.Space F u r X} {z : I → Support.Space F u r Y}
    (h : ∀ i ∈ s, Paired η g (v i) (z i)) :
    Paired η g (∑ i ∈ s, v i) (∑ i ∈ s, z i) := by
  intro L R hl hr hp
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi L R hl hr hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
