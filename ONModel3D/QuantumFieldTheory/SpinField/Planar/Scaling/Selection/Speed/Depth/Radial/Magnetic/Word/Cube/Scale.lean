module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Effective
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Admissible

/-! The aperture used for separation of the survey histories
also leaves enough space for the outer rim of every true wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

open Survey (Index core blocks span thickness Spaced Admissible)
open Stress.Fixed.Construction.Mesh.Root.Block (width center center_dist)
open Recovery.Layer.Band.Tree (combine extent width_extent)
variable {m g H k D : ℕ} {a : Signal.Mark} {w : List Signal.Mark}

theorem scale_bound (hb : 1 < width m) (hg : 0 < g) (hh : 4 ≤ H)
    (hd : width m * (g*H) ≤ a.2.1) (L : ℕ) :
    2 * g * span m g H a L ≤ a.2.1 * width L := by
  have hd' := (Survey.dimensions hb hg (by omega : 0 < H) hd).1
  rw [← width_extent] at hd'
  have hp : 0 < core m g H a := Nat.mul_pos (by omega : 0 < H/4) (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _)
  have hl : L ≤ core m g H a * width L :=
    (show L ≤ width L by unfold width; omega).trans (Nat.le_mul_of_pos_left _ hp)
  have he : 4 * g * core m g H a ≤ a.2.1 := by
    refine le_trans ?_ hd'
    rw [core,← mul_assoc,mul_comm _ (width _),mul_comm 4, mul_assoc g]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ 2*g*(core m g H a * width L + core m g H a * width L) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hl _)
    _ = 4*g*core m g H a * width L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ he

theorem clear (hb : 1 < width m) (hg : 0 < g) (hh : 4 ≤ H)
    (h : Admissible m g k D H w) (L : ℕ) :
    Clear (fun i : Index w => span m g H (w.get i) L)
      (fun i => center 0 L (w.get i).1) := by
  refine ⟨fun i => Survey.span_positive m g hh (w.get i) L,?_⟩
  intro i j hij
  rw [← dist_eq_norm,center_dist]
  have hs (v : Index w) : 2*(g:ℝ)*span m g H (w.get v) L ≤ (w.get v).2.1 * (width L:ℝ) :=
    by exact_mod_cast scale_bound hb hg hh (h.2.2.2 v).1 L
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hg : (0:ℝ) < g)
  linarith only [hs i,hs j,mul_le_mul_of_nonneg_right (h.2.2.1 i j hij).le
    (Nat.cast_nonneg (α := ℝ) (width L))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
