module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Spin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The block sum on radial states. All cells of one block lie in the
unit ball with a fixed room, so the sum contracts like the flow by the
width of the block, up to the number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop

open Finset Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) (h : Joint Q) {m : ℕ}
local notation "G" => magneticExtension (normalizedKernel Q)

/-- The center of one cell, in units of the block. -/
def spot (m : ℕ) (e : Site) : Point 2 := (width m:ℝ)⁻¹ • embed e

/-- The size of one cell, in units of the block. -/
def cell (m : ℕ) : Spacing := ⟨(width m:ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr (width_pos m))⟩

/-- The room around every cell. -/
def eighth : Spacing := ⟨1/8,by norm_num⟩

theorem spot_room {e : Site} (he : e ∈ box m) : radius (spot m e)+(eighth).val ≤ 1 := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have h₁ (i : Fin 3) : (spot m e i)^2 ≤ 1/4 := by
    have h₂ := (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff e m).mp he i
    have h₃ : |(e i:ℝ)| ≤ m := by
      rw [abs_le]
      exact ⟨by exact_mod_cast h₂.1,by exact_mod_cast h₂.2⟩
    have h₄ : spot m e i = (width m:ℝ)⁻¹*(e i:ℝ) := rfl
    have h₅ : |spot m e i| ≤ 1/2 := by
      rw [h₄,abs_mul,abs_of_pos (inv_pos.mpr hw),inv_mul_le_iff₀ hw]
      refine h₃.trans ?_
      unfold width
      push_cast
      linarith only []
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h₅ 2).trans_eq (by norm_num)
  have h₂ : radius (spot m e) ≤ 7/8 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    rw [Fin.sum_univ_three]
    linarith only [h₁ 0,h₁ 1,h₁ 2]
  change radius (spot m e)+1/8 ≤ 1
  linarith only [h₂]

theorem cell_eighth (hm : 8 ≤ width m) : (cell m).val ≤ (eighth).val := by
  change (width m:ℝ)⁻¹ ≤ 1/8
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)

theorem spot_cell (hm : 8 ≤ width m) {e : Site} (he : e ∈ box m) :
    radius (spot m e)+(cell m).val ≤ 1 := (add_le_add le_rfl (cell_eighth hm)).trans (spot_room he)

/-- The sum of the contracted states over all cells of one block. -/
def blockHop (hm : 8 ≤ width m) : space Q Δ →L[ℝ] space Q Δ :=
  ∑ e : ↥(box m), hop s h (spot m e.val) (cell m) (spot_cell hm e.property)

theorem blockHop_apply (hm : 8 ≤ width m) (z : space Q Δ) : blockHop s h hm z =
    ∑ e : ↥(box m), hop s h (spot m e.val) (cell m) (spot_cell hm e.property) z := by
  unfold blockHop
  rw [_root_.sum_apply]

theorem card_box (m : ℕ) : (Fintype.card ↥(box m):ℝ) = (width m:ℝ)^3 := by
  rw [Fintype.card_coe,StatisticalMechanics.PhaseDiagram.Pressure.box_card,Nat.cast_pow]
  rfl

/-- A lowest vector sees the number of cells and the contraction. -/
theorem blockHop_lowest (hm : 8 ≤ width m) {u : space Q Δ} (hu : Eigen G Δ d u) (hl : Lowest u)
    (z : space Q Δ) : ⟪u,blockHop s h hm z⟫ = (width m:ℝ)^(3-d)*⟪u,z⟫ := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  rw [blockHop_apply,inner_sum]
  simp only [hop_lowest s h hu hl]
  rw [sum_const,card_univ,nsmul_eq_mul,card_box,← mul_assoc]
  congr 1
  change (width m:ℝ)^3*((width m:ℝ)⁻¹)^d = _
  rw [Real.inv_rpow hw.le,← Real.rpow_neg hw.le,← Real.rpow_natCast,← Real.rpow_add hw]
  congr 1

/-- The block sum first contracts by the width of the block. -/
theorem blockHop_norm (hm : 8 ≤ width m) (z : space Q Δ) :
    ‖blockHop s h hm z‖ ≤ (width m:ℝ)^3*‖flow G Δ (8/(width m:ℝ)) z‖ := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  have hw' : (8:ℝ) ≤ width m := by exact_mod_cast hm
  have ht : UnitRadius (8/(width m:ℝ)) := ⟨by positivity,(div_le_one hw).mpr hw'⟩
  have hr : (cell m).val = (eighth).val*(8/(width m:ℝ)) := by
    change (width m:ℝ)⁻¹ = 1/8*(8/(width m:ℝ))
    field_simp
  rw [blockHop_apply]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ‖flow G Δ (8/(width m:ℝ)) z‖ fun e _ => ?_).trans_eq
    (by rw [card_univ,nsmul_eq_mul,card_box]))
  rw [hop_flow s h ht hr (spot_room e.property) (spot_cell hm e.property) z]
  exact hop_norm s h _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop
end
