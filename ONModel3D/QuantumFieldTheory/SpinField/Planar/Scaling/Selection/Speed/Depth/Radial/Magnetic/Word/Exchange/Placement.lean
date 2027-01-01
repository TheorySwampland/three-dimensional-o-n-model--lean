module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axial

/-! The rounded neighboring pair supplies two disjoint walls, and one common reference displacement lies inside both calibration margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Rigid (axialUnit axialUnit_exact)
open Magnetic.Word.Cube (Good)
open TreeJet.Replace (relocate)
open Survey (axis)
open Real
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Critical.Interaction
open scoped Classical Topology

variable {ν : State} {hν : IsFreeBoundaryState betaChi ν} {C B η : ℝ}
    {x y : Site} {r n : ℕ} {F G X Y : Observable} {q : Spacing}

open Recovery.Letter
open Recovery.Layer.Band.Tree (combine width_combine)
open Mesh.Root.Block (width width_pos)
open Survey (span thickness)
variable {A : Type} [Fintype A] {m L D E g j : ℕ} {d : Site}
    {a a' : Signal.Mark} {P : Sensor (A × Tag.Bits) 0 L}
    {Q : Sensor (A × Tag.Bits) 0 (combine m L)} {u v κ κ' c : ℝ}
local notation "W" => width (combine m L)
local notation "S" => width L • d
local notation "R" => span m g (thickness 4 j) a (combine m L)
local notation "R'" => span m g (thickness 4 (j+1)) a' L

theorem place (hx : ‖x‖ ≤ 2*(L:ℝ))
    (hmin : 10*L ≤ n) (h₁ : 16*n ≤ D) (h₂ : 16*r ≤ meshRadius q)
    (h₃ : D ≤ meshRadius q) (h₄ : meshRadius q < D+L) :
    offset q x (axis D) ∈ box (10*L) ∧
      Disjoint (StatisticalMechanics.move x (box r)) (StatisticalMechanics.move (axis D) (box n)) := by
  constructor
  · rw [Critical.mem_box_norm,offset]
    have hz : ‖axis (meshRadius q) - axis D‖ ≤ (L:ℝ) := by
      rw [Magnet.axis_distance,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₃))]
      exact sub_le_iff_le_add'.mpr (by exact_mod_cast h₄.le)
    refine (norm_add_le ..).trans ((add_le_add hx hz).trans ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) L]
  refine Finset.disjoint_left.mpr fun t ht ht' => ?_
  rw [Mesh.Root.Block.mem_move_box,← dist_eq_norm] at ht ht'
  have hz := dist_triangle (axis D) t x
  rw [dist_comm (axis D) t] at hz
  have hy := dist_triangle (axis D) x 0
  rw [dist_zero_right,dist_zero_right,Magnet.norm_axis] at hy
  have hs : D ≤ n+r+2*L := Nat.cast_le (α := ℝ) |>.mp (by
    push_cast
    linarith only [ht,ht',hz,hy,hx])
  omega

theorem location (hd : ‖d‖ ≤ 2*(width m:ℝ))
    (hl : width m*D ≤ E) (hu : E < width m*(D+1))
    (hq : meshRadius q = E*width L)
    (hn : 10*W ≤ n) (h₁ : 16*n ≤ D*W) (h₂ : 16*r ≤ E*width L) :
    offset q S (axis (D*W)) ∈ box (10*W) ∧
      Disjoint (StatisticalMechanics.move S (box r)) (StatisticalMechanics.move (axis (D*W)) (box n)) := by
  refine place ?_ hn h₁ (h₂.trans_eq hq.symm) ?_ ?_
  · rw [width_combine,Nat.cast_mul]
    exact norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans_eq (by ring))
  · rw [hq,width_combine]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right _ hl)
  rw [hq,width_combine]
  exact (Nat.mul_lt_mul_of_pos_right hu (width_pos L)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
