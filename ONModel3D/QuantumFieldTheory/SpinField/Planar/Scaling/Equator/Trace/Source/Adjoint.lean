module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Tensor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

/-! Summation by parts with the full one-step enlargement. The
boundary flux of a truncated sensor is retained in the difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

def thicken (B : Finset Site) : Finset Site :=
  B ∪ Finset.univ.biUnion fun i => B.image (· + step i) ∪ B.image (· - step i)

def restrict (B : Finset Site) (f : Site → ℝ) (x : Site) := if x ∈ B then f x else 0

variable (B : Finset Site) (i : Fin 3) (f v : Site → ℝ)

theorem subset_thicken : B ⊆ thicken B := Finset.subset_union_left

theorem plus_mem {x : Site} (h : x ∈ B) : x + step i ∈ thicken B :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)⟩)

theorem minus_mem {x : Site} (h : x ∈ B) : x - step i ∈ thicken B :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩)

theorem restrict_eq (x : Site) : restrict B f x = ∑ y ∈ B, f y * spike y x := by
  simp [restrict, spike]

theorem restrict_sum :
    ∑ x ∈ thicken B, restrict B f x * v x = ∑ x ∈ B, f x * v x := by
  simp only [restrict, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (subset_thicken B)]

theorem adjoint :
    ∑ x ∈ thicken B, delta i (restrict B f) x * v x =
      -∑ x ∈ B, f x * delta i v x := by
  have he (x : Site) : delta i (restrict B f) x =
      ∑ y ∈ B, f y * delta i (spike y) x := by
    simp only [delta, restrict_eq, mul_sub, Finset.sum_sub_distrib]
  simp only [he, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.mul_sum, pairing v (minus_mem B i hy) (plus_mem B i hy), mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference
end
