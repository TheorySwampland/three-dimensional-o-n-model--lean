module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Cost
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family.Frame

/-! A fixed magnetic seed can use any growing localization box that
contains its actual support. The angular table remains that of the seed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Filter MeasureTheory QFTInfra.Foundation
open Thermal.Bond (Observable width)
open Thermal.Bond.Single (vector)
open Thermal.Infrared.Correlation (tick tick_unit)
open Wall.Read (clock Far)
open Wall.Read.Word (ladder)
open Wall.Read.Word.Variable (innerWall response_pair)
open Wall.Read.Word.Start (bounded)
open Angular.Lattice (Angle)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u t w : ℕ → ℕ} {d : ℝ} {p : Ultrafilter ℕ}

theorem comparisons_of_room (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : ∀ i, 0 < t i) (h8 : ∀ᶠ i in p, 8 ≤ t i) (hl : ∀ᶠ i in p, t i ≤ w i)
    (hT : Tendsto w (p : Filter ℕ) atTop) (hroom : ∀ L : ℕ, ∀ᶠ i in p, L*w i ≤ u i) :
    ∀ᶠ r in ladder p, ∀ Z : Angle, Far (u r.2) (clock r.1) (observable Z) →
      evaluation ν hS f u ht d r Z =
        (tick r.1)^d * Wall.Read.Word.Variable.response ν (u r.2) (bounded ν hS f (ht r.2)) (observable Z) := by
  apply eventually_curry_iff.mpr
  refine .of_forall fun j => ?_
  have hpos : 0 < (clock j).val/8 := div_pos (clock j).property (by norm_num)
  filter_upwards [h8,hl,Wall.Dual.Variable.room hroom hT hpos] with i hi hle hR Z hZ
  have ht' : (t i : ℝ) ≤ w i := Nat.cast_le.mpr hle
  exact compare_wall hν hS ht (j,i) hi ((mul_le_mul_of_nonneg_left ht' (by norm_num)).trans_lt hR.2) hZ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Family
end
