module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Factors

/-! Physical invariance under the column and the gates passes
to regularized insertions in both directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut

open Filter
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Disk.Gibbs (Bin Magnetic)
open Positive.Disk.Split (Mask Base Column Reduces Stable Carries actual)
open Positive.Disk.Cone (Member)
open ContinuousLinearMap (adjoint)

variable {I : Type} [Fintype I] {U : Ultrafilter ℕ}
    {d : ℕ → ℕ} {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}
    {u : ∀ i, Column (S i)} {b : ∀ i, Bin (S i) I}
    {P : Fiber} {F : Frame P (U : Filter ℕ)}

theorem reduces (hp : Carries F (fun i x => actual (hd i) (u i).project x))
    (hm : Magnetic F b) :
    Reduces F hd u (fun i => unscaled (u i) (b i)) := by
  constructor
  · intro k x hx
    change Member F (fun i => raw (u i) (b i) (hd i) k (x i))
    simp only [compose]
    exact hm k _ (hp _ hx)
  intro k x hx
  change Member F (fun i => adjoint (raw (u i) (b i) (hd i) k) (x i))
  simp only [compose_back]
  exact hp _ (hm k _ hx)

theorem regularize [CompleteSpace P.E] (hr : Reduces F hd u (fun i => unscaled (u i) (b i)))
    {δ : ℝ} (hδ : 0 < δ) :
    Reduces F hd u (fun i => cells (u i) (b i) hδ) := by
  have ht (i : ℕ) (k : I) (p : Base (S i)) : |‖piece (u i) (b i) p.2 k‖^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (piece_le _ _ p.2 k)
  constructor
  · intro k x hx
    refine ((hr.first k).comp (hr.second k)).functional Stable.id (hr.forward k _ hx)
      (a := fun i p => ‖piece (u i) (b i) p.2 k‖^2) ?_ (fun i => ht i k)
      (Bin.regularizer_continuous hδ) ?_
    · exact fun i => triple (u i) (b i) (hd i) k (x i)
    exact fun i => normalized (u i) (b i) (hd i) hδ k (x i)
  intro k x hx
  refine ((hr.second k).comp (hr.first k)).functional Stable.id (hr.back k _ hx)
    (a := fun i p => ‖piece (u i) (b i) p.2 k‖^2) ?_ (fun i => ht i k)
    (Bin.regularizer_continuous hδ) ?_
  · exact fun i => triple_back (u i) (b i) (hd i) k (x i)
  exact fun i => normalized_back (u i) (b i) (hd i) hδ k (x i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Cut
end
