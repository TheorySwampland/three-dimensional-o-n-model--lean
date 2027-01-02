module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Sensor
import Mathlib.Tactic.Linarith

/-! One strict gap separates both the recorded inputs and the enlarged microscopic boxes, at every sensor scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Critical NonGaussian MeasureTheory Finset WordJet TreeJet Reference
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Relay.Layout (Placed domain)
open scoped Classical

variable {A : Type} [Fintype A] {m N j d t k L B : ℕ} {p q : Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor A 0 L}
    {K : Channel (width m) A} {Q : Model (↥(domain m j) → A)}
    {C r δ η H e : ℝ}
local notation "R" => TreeJet.Layout.outer m (j^N)
local notation "O" => fun d p => TreeJet.Entry.Output A (TreeJet.Layout.report m (j^N) d p)

theorem disjoint_outer (u : Placed m N j d p) (v : Placed m N j t q)
    (h : 4*((d:ℝ)+t) < ‖p-q‖) :
    Disjoint (↑((R) d p) : Set Site) ↑((R) t q) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have he := norm_sub_le_norm_sub_add_norm_sub p x q
  rw [norm_sub_rev p x] at he
  linarith only [u.room.limit hx,v.room.limit hy,h,he,Nat.cast_nonneg (α := ℝ) d,
    Nat.cast_nonneg (α := ℝ) t]

theorem disjoint_box (L : ℕ) (h : 4*((d:ℝ)+t) < ‖p-q‖) :
    Disjoint (StatisticalMechanics.move (center 0 L p) (box (4*(width L*d))))
      (StatisticalMechanics.move (center 0 L q) (box (4*(width L*t)))) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have he := dist_triangle (center 0 L p) x (center 0 L q)
  rw [Block.center_dist,dist_comm _ x,dist_eq_norm,dist_eq_norm] at he
  have hp := (Block.mem_move_box _ _ _).mp hx
  have hq := (Block.mem_move_box _ _ _).mp hy
  have hl : (0:ℝ) < width L := Nat.cast_pos.mpr (Block.width_pos L)
  push_cast at hp hq
  linarith only [hp,hq,he,mul_lt_mul_of_pos_left h hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
