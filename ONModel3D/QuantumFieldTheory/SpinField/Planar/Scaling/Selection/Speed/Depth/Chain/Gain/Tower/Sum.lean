module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-! Absolute prediction on the reference cube is homogeneous and
subadditive, so its local bounds can be summed over the cutoff pieces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

open MeasureTheory
open Stress.Fixed Stress.Fixed.Construction

theorem projected_nonneg (L : ℕ) (F : Observable) : 0 ≤ projected L F :=
  integral_nonneg fun _ => abs_nonneg _

theorem projected_smul (L : ℕ) (F : Observable) (c : ℝ) :
    projected L (c • F) = |c| * projected L F := by
  simp only [projected,gibbsAverage,Pi.smul_apply,smul_eq_mul,integral_const_mul,abs_mul]

theorem projected_add (L : ℕ) {F G : Observable} (hf : Continuous F) (hg : Continuous G) :
    projected L (F+G) ≤ projected L F + projected L G := by
  have hF : IsBoundedObservable F := .of_continuous hf
  have hG : IsBoundedObservable G := .of_continuous hg
  have hi := (hF.gibbsAverage (box (L-1))).abs.integrable (freeCube (reference L))
  have hj := (hG.gibbsAverage (box (L-1))).abs.integrable (freeCube (reference L))
  unfold projected
  rw [← integral_add hi hj]
  refine integral_mono (((hF.add hG).gibbsAverage _).abs.integrable _) (hi.add hj) fun σ => ?_
  have he : gibbsAverage (box (L-1)) (F+G) σ =
      gibbsAverage (box (L-1)) F σ + gibbsAverage (box (L-1)) G σ :=
    integral_add (hF.integrable _) (hG.integrable _)
  rw [he]
  exact abs_add_le _ _

theorem projected_sum {ι : Type*} (L : ℕ) (I : Finset ι) (F : ι → Observable)
    (hf : ∀ i ∈ I, Continuous (F i)) :
    projected L (∑ i ∈ I, F i) ≤ ∑ i ∈ I, projected L (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [projected,gibbsAverage]
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    have hI i (hi : i ∈ I) : Continuous (F i) := hf i (Finset.mem_insert_of_mem hi)
    have hc : Continuous (∑ i ∈ I, F i) := by
      rw [show (∑ i ∈ I, F i) = fun σ => ∑ i ∈ I, F i σ by
        funext σ
        rw [Finset.sum_apply]]
      exact continuous_finsetSum I hI
    exact (projected_add L (hf j (Finset.mem_insert_self _ _)) hc).trans
      (add_le_add le_rfl (ih hI))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
