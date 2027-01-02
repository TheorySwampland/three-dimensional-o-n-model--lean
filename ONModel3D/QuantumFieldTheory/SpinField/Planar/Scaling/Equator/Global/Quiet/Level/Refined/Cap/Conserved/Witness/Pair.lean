module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Center two nearby magnetic points and rotate the unit separation to their direction. In the observation plane the rotation can be chosen to preserve the normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Visible.Spin (Family)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Eliminate.Origin.Cap.Traction (SpinTwo)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ} {m : Fin 2}
    {x : Config 2 2} {p : Point 2} {B : Tensor}
    {T : Family (Primary G Δ 3)} {Q : FieldLaw 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Thermal.Dose.Neutral.Dipole (align axis_unit)
open Current.Multiple (radius_triangle)

def small (x : Config 2 2) := Good x ∧ ∀ i, radius (x i) < 1/3

def diff (x : Config 2 2) := x 0 - x 1

def center (x : Config 2 2) := (1/2:ℝ) • (x 0 + x 1)

def diameter (p : Point 2) : Config 2 2 := ![(1/2:ℝ) • p,-((1/2:ℝ) • p)]

def reference := diameter (axis 0)

def flat (x : Config 2 2) := ∀ i, x i 2 = 0

theorem diff_ne (hx : Good x) : diff x ≠ 0 := sub_ne_zero.mpr (hx.1.ne (by decide))

theorem small.eventually (hx : small x) : ∀ᶠ y in 𝓝 x, small y := by
  have hs : ∀ᶠ y in 𝓝 x, ∀ i, radius (y i) < 1/3 := eventually_all.mpr fun i =>
    (continuous_radius.comp (continuous_apply i)).continuousAt.eventually_lt_const (hx.2 i)
  exact hx.1.eventually.and hs

theorem small.center (hx : small x) : ‖-center x‖ < 1/3 := by
  rw [norm_neg]
  apply lt_of_le_of_lt (Collision.norm_le_radius _)
  rw [interaction_radius,Witness.center,radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [radius_triangle (x 0) (x 1),hx.2 0,hx.2 1]

theorem small.unit (hx : small x) : UnitRadius (radius (diff x)) := by
  refine ⟨radius_pos (diff_ne hx.1),?_⟩
  have h := radius_triangle (x 0) (-(x 1))
  rw [radius_neg,← sub_eq_add_neg] at h
  unfold diff
  linarith only [h,hx.2 0,hx.2 1]

theorem centered (x : Config 2 2) :
    (fun i => x i + -center x) = diameter (diff x) := by
  funext i
  fin_cases i <;> simp [diameter,diff,center] <;> module

theorem diameter_ne (hp : p ≠ 0) : diameter p 0 ≠ diameter p 1 := by
  have he : diff (diameter p) = p := by
    simp [diff,diameter]
    module
  exact sub_ne_zero.mp (show diff (diameter p) ≠ 0 by rw [he];exact hp)

theorem diameter_good (hp : p ≠ 0) (hr : radius p ≤ 1) : Good (diameter p) := by
  have hn := smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) hp
  refine ⟨Matrix.injective_pair_iff_ne.mpr (diameter_ne hp),?_,?_⟩
  · intro i
    fin_cases i
    · exact hn
    exact neg_ne_zero.mpr hn
  intro i
  fin_cases i
  · change radius ((1/2:ℝ) • p) < 1
    rw [radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hr]
  change radius (-((1/2:ℝ) • p)) < 1
  rw [radius_neg,radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [hr]

theorem axis_length : radius (axis 0 : Point 2) = 1 := axis_unit

theorem reference_good : Good reference := by
  have hp : (axis 0:Point 2) ≠ 0 := by simp [axis]
  exact diameter_good hp axis_length.le

theorem turn_exists (hp : p ≠ 0) :
    ∃ B : Tensor, B.transpose * B = 1 ∧
      radius p • B.mulVec (axis 0) = p ∧ (p 2 = 0 → B.mulVec (axis 2) = axis 2) := by
  have ht := radius_pos hp
  have he : radius (radius p • (axis 0 : Point 2)) = radius p := by
    rw [radius_smul ht.le,axis_length,mul_one]
  obtain ⟨B,hB,hq,hf⟩ := align he
  rw [Matrix.mulVec_smul] at hq
  refine ⟨B,hB,hq,fun h => hf _ ?_⟩
  simp [axis,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Witness
end
