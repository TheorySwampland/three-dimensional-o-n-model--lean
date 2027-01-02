module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Batch

/-! Regroup independent retained and exterior words after the exact sum at a fixed marked assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset
open scoped Classical

variable {I J K V : Type} {W : I → Type} {X : V → Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype V] [∀ i, Fintype (W i)] [∀ v, Fintype (X v)]

theorem order (p : I → ℝ) (f : ∀ i, J → K → V → W i → ℝ)
    (g : ∀ i, K → ∀ v, W i → X v → ℝ)
    (e : ∀ i a v w, ∑ x, f i x a v w = ∑ u, g i a v w u) :
    (∑ i, p i * ∑ x, ∑ a, ∑ v, ∑ w, f i x a v w) =
      ∑ v, ∑ u, ∑ a, ∑ i, p i * ∑ w, g i a v w u := by
  have h (i : I) :
      (∑ x, ∑ a, ∑ v, ∑ w, f i x a v w) =
        ∑ a, ∑ v, ∑ u, ∑ w, g i a v w u := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    exact (sum_congr rfl (fun w _ => e i a v w)).trans sum_comm
  simp_rw [h,mul_sum]
  rw [sum_comm]
  have group (a : K) :
      (∑ i, ∑ v, ∑ u, ∑ w, p i * g i a v w u) =
        ∑ v, ∑ u, ∑ i, ∑ w, p i * g i a v w u := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_comm
  simp_rw [group]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
