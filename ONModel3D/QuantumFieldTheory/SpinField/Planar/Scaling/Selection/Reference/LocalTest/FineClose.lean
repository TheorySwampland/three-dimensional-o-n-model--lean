module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.RootClose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Truncate

/-! A rapidly vanishing correction controls the true finite gamma input to the punctured posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open Meet.Reading.Orbit.Insertion
open Reference.Action MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [DecidableEq ι] {m : ℕ} {B : Channel (width m) A} {hB : B.push q = q}
    (e : Estimates hB) (h : Action.Series ι (regular hB)) (h0 : Series.term 0 h = 0)
    (hh : Homogeneous q)

theorem fine_entry_close (i : Site) (d : ι →₀ ℕ) :
    Close (fun n => (weight_site e h h0 n i).entry d)
      (fun _ => (weight_root e h h0 hh i).entry d) := by
  let H : Potential ι hB := fun n c => Meet.Restart.Layer.split hB n i (Series.term c h)
  let G : Potential ι hB := fun _ c => Meet.Restart.Layer.touch hB hh i (Series.term c h)
  have hH (n) : H n 0 = 0 := by unfold H; rw [h0,Meet.Restart.Layer.split_zero]
  have hG (n) : G n 0 = 0 := by unfold G; rw [h0,Meet.Restart.Layer.touch_zero]
  have ht (c) : Close (fun n => H n c) (fun n => G n c) :=
    Meet.Restart.Layer.split_close hB hh i (Series.term c h)
  exact close_entry e hH hG (fun c => (ht c).moderate (Moderate.const _)) ht d

theorem fine_delete_close (i : Site) (f : regular hB) (d : ι →₀ ℕ) :
    Close (fun n => (weight_site e h h0 n i).gamma i d f)
      (fun _ => (weight_root e h h0 hh i).gamma i d f) :=
  density_close (fine_entry_close e h h0 hh i) i f d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
