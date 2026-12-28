module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lattice

/-! Choose one regularization parameter for a given accuracy after
the finite Gibbs partition and its coefficient bound are fixed. -/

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

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Split (Mask Operator Visible Refines)

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {P : Fiber} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {F : Frame P l} {Y : ∀ i, Operator (S i)}

/-- Approximate before regularizing. The number of labels and the
bound of the exterior coefficients can depend on the error. -/
def Discretizes (F : Frame P l) (hd : ∀ i, 1 ≤ d i) (Y : ∀ i, Operator (S i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ (m : ℕ) (M : ℝ) (b : ∀ i, Bin (S i) (Fin m)), 0 ≤ M ∧
    (∀ᶠ i in l, (b i).Near (hd i) M ε) ∧
    ∀ δ : ℝ, ∀ hδ : 0 < δ,
      Visible F hd (fun i => column (S i)) (fun i => (b i).cells hδ) Y

theorem Discretizes.refines (hdc : Discretizes F hd Y) :
    Refines F hd (fun i => column (S i)) Y := by
  intro ε hε
  obtain ⟨m,M,b,hm,ha,hv⟩ := hdc (ε/4) (by positivity)
  let r := (ε/2) / (m*M + 1)
  have hr : 0 < r := by unfold r; positivity
  have hδ := pow_pos hr 2
  refine ⟨m,fun i => (b i).cells hδ,hv _ hδ,.of_forall fun i => (b i).cells_nonnegative hδ,?_⟩
  filter_upwards [ha] with i hi
  refine (hi.estimate hδ).trans ?_
  rw [Fintype.card_fin,Real.sqrt_sq hr.le]
  have he : r * (m*M + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith only [he,hr]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
