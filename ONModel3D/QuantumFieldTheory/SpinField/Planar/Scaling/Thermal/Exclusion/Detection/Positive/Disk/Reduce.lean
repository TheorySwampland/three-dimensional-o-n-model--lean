module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Discretize

/-! Preservation of the physical subspace by raw cell insertions
suffices for every regularization and every signed disk action. -/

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
open Split (Mask Operator Reduces Stable actual)
open Disk.Cone (Member Acts)

variable {ι : Type*} {J : Type} [Fintype J] {u : Ultrafilter ι}
  {d : ι → ℕ} {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}
  {b : ∀ i, Bin (S i) J} {P : Fiber} [CompleteSpace P.E]
  {F : Frame P (u : Filter ι)}

theorem regularize (hr : Reduces F hd (fun i => column (S i)) (fun i => (b i).unscaled))
    {δ : ℝ} (hδ : 0 < δ) :
    Reduces F hd (fun i => column (S i)) (fun i => (b i).cells hδ) := by
  have ht (i : ι) (j : J) (p : Split.Base (S i)) : |‖(b i).piece p.2 j‖^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) ((b i).piece_le p.2 j)
  constructor
  · intro j x hx
    refine ((hr.first j).comp (hr.second j)).functional Stable.id (hr.forward j _ hx)
      (a := fun i p => ‖(b i).piece p.2 j‖^2) ?_ (fun i => ht i j)
      (Bin.regularizer_continuous hδ) ?_
    · exact fun i => (b i).triple (hd i) j (x i)
    exact fun i => (b i).normalized (hd i) hδ j (x i)
  intro j x hx
  refine ((hr.second j).comp (hr.first j)).functional Stable.id (hr.back j _ hx)
    (a := fun i p => ‖(b i).piece p.2 j‖^2) ?_ (fun i => ht i j)
    (Bin.regularizer_continuous hδ) ?_
  · exact fun i => (b i).triple_back (hd i) j (x i)
  exact fun i => (b i).normalized_back (hd i) hδ j (x i)

/-- Only unnormalized cell actions occur in the approximation
hypothesis. It does not depend on the operator to be realized. -/
def Covers (F : Frame P (u : Filter ι)) (S : ∀ i, Mask (d i)) (hd : ∀ i, 1 ≤ d i) : Prop :=
  ∀ ε > (0:ℝ), ∃ (m : ℕ) (M : ℝ) (b : ∀ i, Bin (S i) (Fin m)), 0 ≤ M ∧
    (∀ᶠ i in u, (b i).Near (hd i) M ε) ∧
    Reduces F hd (fun i => column (S i)) (fun i => (b i).unscaled)

theorem Covers.discretizes {Y : ∀ i, Operator (S i)} {A : P.E →L[ℝ] P.E}
    (hc : Covers F S hd) (hw : Member F (fun i => (column (S i)).reference (hd i)))
    (ha : Acts F (fun i => actual (hd i) (Y i)) A) : Discretizes F hd Y := by
  intro ε hε
  obtain ⟨m,M,b,hM,hb,hr⟩ := hc ε hε
  exact ⟨m,M,b,hM,hb,fun _ hδ => (regularize hr hδ).visible hw ha⟩

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
