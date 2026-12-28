module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Bare

/-! Normalizing a cell and normalizing its adjoint use the same
continuous function of the conditional cell mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Multiple rim)
open Cross.Plane (State)
open ContinuousLinearMap (adjoint)

variable {S : Mask h} {J : Type} [Fintype J] (b : Bin S J) (hh : 1 ≤ h)
  {δ : ℝ} (hδ : 0 < δ)

def regularizer (δ t : ℝ) := (Real.sqrt (max t 0 + δ))⁻¹

theorem regularizer_continuous (hδ : 0 < δ) : Continuous (regularizer δ) :=
  (((continuous_id.max continuous_const).add continuous_const).sqrt).inv₀
    (fun _ => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right ..) hδ)).ne')

theorem normalized (j : J) (x : State) :
    Multiple S hh ((column S).insert (b.cells hδ) hh j x)
      (b.raw hh j x) (fun p => regularizer δ (‖b.piece p.2 j‖^2)) := by
  filter_upwards [Split.actual_ae hh ((column S).place (b.cells hδ) j) x,
    b.raw_ae hh j x] with p he ht
  rw [Split.Column.insert,he,ht,regularizer,max_eq_left (sq_nonneg _)]
  exact smul_comm ⟪(column S).wave p.2,rim S hh x p⟫_ℝ
    (Real.sqrt (‖b.piece p.2 j‖^2 + δ))⁻¹ (b.piece p.2 j)

theorem normalized_back (j : J) (x : State) :
    Multiple S hh (adjoint ((column S).insert (b.cells hδ) hh j) x)
      (adjoint (b.raw hh j) x) (fun p => regularizer δ (‖b.piece p.2 j‖^2)) := by
  filter_upwards [(column S).adjoint_insert (b.cells hδ) hh j x,b.raw_adjoint hh j x]
    with p he ht
  rw [he,ht,regularizer,max_eq_left (sq_nonneg _)]
  change ⟪(Real.sqrt (‖b.piece p.2 j‖^2 + δ))⁻¹ • b.piece p.2 j,rim S hh x p⟫_ℝ •
    (column S).wave p.2 = _
  rw [real_inner_smul_left,smul_smul]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
