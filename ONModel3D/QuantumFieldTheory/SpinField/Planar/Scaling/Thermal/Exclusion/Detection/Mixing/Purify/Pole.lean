module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned

/-! Locate the two half-space readings strictly inside one
larger prediction cube. Reflection preserves the individual price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)
open MeasureTheory StatisticalMechanics PhaseDiagram
open Wall (Observable vacuum)
open Positive.Cross (wave)
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Positive.Opposite (reverse)
open Positive.Transfer (plane)
open Stiffness.Markov (given lower integral_mirror_sq)
open CenterPlane (measurable_observed)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open Critical (mem_box_norm)
open Stress.Fixed.Construction (boxWord)
open Stress.Fixed.Gap.Compact (ApartAt)
open Stress.Fixed.Shell.Arm (move_subset)

variable {p r : ℕ} {X : Observable}

def height (p : ℕ) : Site := Pi.single 2 (p:ℤ)

def poles (p : ℕ) : Fin 2 → Site := ![height p,-height p]

theorem poles_mem (p : ℕ) (i : Fin 2) : poles p i ∈ box p := by
  have hu : ‖height p‖ = p := by simp [height,Pi.norm_single]
  apply mem_box_norm.mpr
  fin_cases i
  · exact hu.le
  · exact (norm_neg _).trans_le hu.le

theorem poles_separate (hr : 0 < r) (hp : 16*r ≤ p) :
    ApartAt (poles p) (fun _ => r) := by
  have hh : 10*((r:ℝ)+r) < dist (-height p) (height p) := by
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ 2)
    rw [Int.norm_eq_abs,Pi.sub_apply,Pi.neg_apply,height,Pi.single_eq_same]
    exact_mod_cast (by rw [abs_of_nonpos (by omega)]; omega :
      (10:ℤ)*((r:ℤ)+r) < |-(p:ℤ)-p|)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rw [dist_comm]
    exact hh
  · exact hh
  · exact (hij rfl).elim

theorem poles_cover (hp : 16*r ≤ p) (i : Fin 2) :
    StatisticalMechanics.move (poles p i) (box (4*r)) ⊆ box (4*p-1) :=
  move_subset (poles_mem p i) (by omega)

theorem reverse_eq (X : Observable) (σ) :
    reverse X σ = X (σ ∘ (Normal.axis 2).mirror 0) := by
  change X (σ ∘ axisReflection 2 (2*0)) = _
  rw [mul_zero,Normal.axis_mirror]

theorem reverse_box (hx : DependsOn X (box r : Set Site)) :
    DependsOn (reverse X) (box r : Set Site) := by
  intro σ τ he
  rw [reverse_eq,reverse_eq]
  let n := Normal.axis 2
  refine hx fun u hu => he (n.mirror 0 u) ?_
  have h := (n.mirror_isometry 0).dist_eq u 0
  rw [show n.mirror 0 0 = 0 by simp, dist_zero_right, dist_zero_right] at h
  exact mem_box_norm.mpr (h.trans_le (mem_box_norm.mp hu))

theorem reverse_price (r : ℕ) (X : Observable) :
    prediction (reverse X) r = prediction X r := by
  rw [show ⇑(reverse X) = _ from funext (reverse_eq X)]
  exact Stress.Fixed.prediction_mirror ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
