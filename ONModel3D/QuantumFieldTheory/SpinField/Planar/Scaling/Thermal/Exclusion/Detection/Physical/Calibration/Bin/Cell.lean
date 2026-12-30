module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Regular

/-! Raw and normalized insertions of the angular cells of a column.
Normalization uses only a positive regularization parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical InnerProductSpace Topology
open Thermal.Exclusion.Detection.Positive (prior)
open Positive.Disk.Gibbs (Bin)
open Positive.Disk.Split (Mask Rim Core Outer Space Column Cells Nonnegative actual rim)
open Positive.Cross.Plane (State)
open ContinuousLinearMap (adjoint)
variable {h : ℕ} {S : Mask h} {I : Type} (u : Column S) (b : Bin S I)

open Positive.Disk.Split (actual_ae)
variable [Fintype I]

def unscaled : Cells S I where
  bin z := ⟨piece u b z,piece_le u b z,orthogonal u b z⟩
  measurable := Cut.measurable u b

variable {δ : ℝ} (hδ : 0 < δ)

def cells : Cells S I where
  bin z := Positive.Partition.regularize (piece u b z) (orthogonal u b z) hδ
  measurable := by
    have hc : Continuous (fun v : I → Space S => fun k =>
        (Real.sqrt (‖v k‖^2 + δ))⁻¹ • v k) := by
      refine continuous_pi fun k => ?_
      exact (((((continuous_apply k).norm.pow 2).add continuous_const).sqrt).inv₀
        (fun _ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ)).ne')).smul
          (continuous_apply _)
    exact hc.comp_aestronglyMeasurable (Cut.measurable u b)

theorem cells_nonnegative (hu : u.Nonneg) : Nonnegative (cells u b hδ) := by
  filter_upwards [hu] with z hz k
  let a := (Real.sqrt (‖piece u b z k‖ ^ 2 + δ))⁻¹
  filter_upwards [hz,piece_ae u b z k,Lp.coeFn_smul a (piece u b z k)] with x hx he hs
  change 0 ≤ (a • piece u b z k : Space S) x
  rw [hs,Pi.smul_apply,smul_eq_mul,he]
  refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
  by_cases h : x ∈ b.region z k
  · rwa [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h]

variable (hh : 1 ≤ h)

def raw (k : I) := u.insert (unscaled u b) hh k

theorem raw_ae (k : I) (x : State) :
    ∀ᵐ p ∂Positive.Disk.Split.law S, rim S hh (raw u b hh k x) p =
      ⟪u.wave p.2,rim S hh x p⟫_ℝ • piece u b p.2 k :=
  actual_ae hh (u.place (unscaled u b) k) x

theorem raw_adjoint (k : I) (x : State) :
    ∀ᵐ p ∂Positive.Disk.Split.law S, rim S hh (adjoint (raw u b hh k) x) p =
      ⟪piece u b p.2 k,rim S hh x p⟫_ℝ • u.wave p.2 :=
  u.adjoint_insert (unscaled u b) hh k x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut
end
