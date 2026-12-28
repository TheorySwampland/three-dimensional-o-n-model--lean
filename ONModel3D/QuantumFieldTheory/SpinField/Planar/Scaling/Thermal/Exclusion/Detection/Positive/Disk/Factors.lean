module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Reduce

/-! The angular gates and one common Gibbs projection suffice
for all regularized insertions and their adjoints. -/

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
open Split (Mask Carries Reduces actual)

variable {ι : Type*} {J : Type} [Fintype J] {l : Filter ι}
  {d : ι → ℕ} {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}
  {b : ∀ i, Bin (S i) J} {P : Fiber} {F : Frame P l}

def Invariant (F : Frame P l) (S : ∀ i, Mask (d i)) (hd : ∀ i, 1 ≤ d i) : Prop :=
  Carries F (fun i x => actual (hd i) (column (S i)).project x)

def Magnetic (F : Frame P l) (b : ∀ i, Bin (S i) J) : Prop :=
  ∀ j, Carries F (fun i x => (b i).gate j x)

theorem Invariant.reduces (hp : Invariant F S hd) (hm : Magnetic F b) :
    Reduces F hd (fun i => column (S i)) (fun i => (b i).unscaled) := by
  constructor
  · intro j x hx
    change Disk.Cone.Member F (fun i => (b i).raw (hd i) j (x i))
    simp only [Bin.compose]
    exact hm j _ (hp _ hx)
  intro j x hx
  change Disk.Cone.Member F (fun i => ContinuousLinearMap.adjoint ((b i).raw (hd i) j) (x i))
  simp only [Bin.compose_back]
  exact hp _ (hm j _ hx)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
