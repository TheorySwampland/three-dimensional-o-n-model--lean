module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Law

/-! Put the two insertion points in a common translation ball.
The resulting radius is the dimensionless Euclidean distance
appearing in the dipole response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial hiding step shrink
open Stress.Insertion.Radial.Buffer
open Stress.Geometry
open NonGaussian.Pairing
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ} {z : Point 2}

open Stress.Insertion.Wick (radius_comp)
open Neutral.Dipole (shift)

theorem configuration (i : Fin 3) {y : Point 2} (hy : y ≠ 0) (hy' : radius y < 1/4) :
    ∃ v w : Point 2, v ≠ 0 ∧ radius v < 1/3 ∧ ‖w‖ < 1/3 ∧ Good (shift ![v,-v] w) ∧
      v + w = site i ∧ -v + w = shrink • y ∧
      2 * radius v = (1/2:ℝ) * radius (axis i - (1/2:ℝ) • y) := by
  let a := site i
  let b := shrink • y
  let v := (1/2:ℝ) • (a-b)
  let w := (1/2:ℝ) • (a+b)
  have h₁ : v + w = a := by unfold v w; module
  have h₂ : -v + w = b := by unfold v w; module
  have ha : radius a = 1/2 := site_radius i
  have hb : radius b < 1/16 := by
    unfold b
    rw [radius_smul shrink_pos.le]
    unfold shrink
    linarith only [hy']
  have hn : a ≠ b := by
    intro he
    rw [he] at ha
    linarith only [ha,hb]
  refine ⟨v,w,smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) (sub_ne_zero.mpr hn),?_,?_,?_,h₁,h₂,?_⟩
  · have hh := radius_comp (a-b) a
    rw [sub_right_comm,sub_self,zero_sub,radius_neg] at hh
    unfold v
    rw [radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [ha,hb,hh]
  · refine (Collision.norm_le_radius w).trans_lt ?_
    have hh := radius_comp (a+b) a
    rw [add_sub_cancel_left] at hh
    unfold w
    rw [interaction_radius,radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [ha,hb,hh]
  · have he : shift ![v,-v] w = ![a,b] := by
      funext j
      fin_cases j
      · exact h₁
      exact h₂
    rw [he]
    refine ⟨Matrix.injective_pair_iff_ne.mpr hn,?_,?_⟩
    · intro j
      fin_cases j
      · exact site_ne _
      exact smul_ne_zero shrink_pos.ne' hy
    intro j
    fin_cases j
    · exact site_inside _
    exact hb.trans (by norm_num)
  · have he : a-b = (1/2:ℝ) • (axis i - (1/2:ℝ) • y) := by
      unfold a b site shrink
      module
    unfold v
    rw [he,radius_smul (by norm_num : (0:ℝ) ≤ 1/2),radius_smul (by norm_num : (0:ℝ) ≤ 1/2)]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
