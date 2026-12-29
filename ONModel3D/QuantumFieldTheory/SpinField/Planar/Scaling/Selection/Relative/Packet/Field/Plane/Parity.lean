module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing the mean and averaging just the internal half-turn
does not change any pairing with a translated invariant potential.
In particular this projection does not rotate the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Reference Meet.Reading Filter
open Critical hiding halfTurn
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Meet.Restart.Layer (unitTest average average_unit shiftMap shift_mean)
open Orbit (source localize_one)
open Recovery.Letter.Restart.Symmetry (site)

def centered (x : regular v.fixed) : regular v.fixed :=
  (1/2 : ℝ) • (x + v.U.onTest v.fixed halfTurn x) -
    average v.fixed x • unitTest v.estimates

theorem centered_mean (x : regular v.fixed) : average v.fixed (centered v x) = 0 := by
  rw [centered,map_sub,map_smul,map_smul,map_add,v.U.onTest_mean,average_unit,
    smul_eq_mul,smul_eq_mul]
  ring

theorem centered_even (x : regular v.fixed) :
    v.U.onTest v.fixed halfTurn (centered v x) = centered v x := by
  rw [centered,map_sub,map_smul,map_smul,map_add,v.U.onTest_unit,
    ← v.U.onTest_mul,show halfTurn * halfTurn = 1 from rfl,v.U.onTest_one,add_comm x]

theorem centered_local {n : ℕ} {x : regular v.fixed} (hx : Localized n x) :
    Localized n (centered v x) := by
  have h : (source v.fixed).localize (cubes.box n) (unitTest v.estimates).val =
      (unitTest v.estimates).val := localize_one _ _
  unfold Localized centered
  rw [Submodule.coe_sub,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    Submodule.coe_add,v.U.onTest_apply,map_sub,map_smul,map_smul,map_add,
    v.U.operator_localize,hx,h]

theorem centered_norm (x : regular v.fixed) :
    ‖(centered v x).val‖ ≤ 2 * ‖x.val‖ := by
  have he : ‖(unitTest v.estimates).val‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact average_unit v.estimates
  have hu : ‖(unitTest v.estimates).val‖ = 1 := by
    nlinarith only [he,norm_nonneg (unitTest v.estimates).val]
  have hh : |average v.fixed x| ≤ ‖x.val‖ :=
    Hilbert.law_bound v.q (Reverse.positive v.fixed) _
  rw [centered,Submodule.coe_sub,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,Submodule.coe_add,v.U.onTest_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,hu,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have ht := norm_add_le x.val (v.U.operator halfTurn x.val)
  rw [v.U.operator_norm] at ht
  linarith only [ht,hh]

theorem action_inner (g : Group3) (x y : regular v.fixed) :
    ⟪(v.U.onTest v.fixed g x).val,(v.U.onTest v.fixed g y).val⟫ = ⟪x.val,y.val⟫ := by
  let E : Hilbert v.q →ₗᵢ[ℝ] Hilbert v.q :=
    ⟨(v.U.operator g).toLinearMap,v.U.operator_norm g⟩
  exact E.inner_map_map x.val y.val

theorem centered_pair {g : regular v.fixed} (hg : g ∈ v.U.Sym v.fixed)
    (x : regular v.fixed) (i : Site) :
    ⟪(centered v x).val,(shiftMap v.fixed v.homogeneous i g).val⟫ =
      ⟪x.val,(shiftMap v.fixed v.homogeneous i g).val⟫ := by
  have hm : ⟪(unitTest v.estimates).val,(shiftMap v.fixed v.homogeneous i g).val⟫ = 0 :=
    (shift_mean v.fixed v.homogeneous i g).trans hg.1
  have hh := action_inner v halfTurn x (shiftMap v.fixed v.homogeneous i g)
  rw [v.U.onTest_shift,v.sites,show halfTurn.1 = 1 from rfl,map_one,hg.2] at hh
  change ⟪(v.U.onTest v.fixed halfTurn x).val,(shiftMap v.fixed v.homogeneous i g).val⟫ = _ at hh
  rw [centered,Submodule.coe_sub,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
    Submodule.coe_add,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    inner_add_left,hm,hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
