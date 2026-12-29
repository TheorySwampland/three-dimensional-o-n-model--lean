module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Volume
import Mathlib.Tactic.Linarith

/-! # Adding the information of several disjoint sets

Each set is read after the ones before it. The remaining sites of the
record cost only their information about the current set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift

open Finset MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J D P G H : Finset Site}
    {A W : ℕ → Finset Site} {m : ℕ}

theorem cmi_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) (J G : Finset Site) :
    Layer.cmi ν J ∅ G = 0 := by
  simp only [Layer.cmi,union_empty]
  ring

theorem chain (ν : ProbabilityMeasure (SpinConfiguration 2)) (J G : Finset Site)
    (A : ℕ → Finset Site) (m : ℕ) :
    (∑ i ∈ range m, Layer.cmi ν (J ∪ (range i).biUnion A) (A i) G) =
      Layer.cmi ν J ((range m).biUnion A) G := by
  induction m with
  | zero => simp [cmi_empty]
  | succ m ih =>
    rw [sum_range_succ,ih,range_add_one,biUnion_insert,union_comm (A m),successive]

theorem exchange (hν : IsFreeBoundaryState betaChi ν) (h : Disjoint P D) :
    Layer.cmi ν (J ∪ D) P G ≤ Layer.cmi ν J P G + Layer.cmi ν (J ∪ G) P D := by
  have h₁ := successive ν J D G P
  have h₂ := successive ν J G D P
  rw [union_comm G D] at h₂
  have h₃ := cmi_nonneg (J := J) hν h
  rw [swap ν J P D] at h₃
  rw [swap ν (J ∪ D) P G,swap ν J P G,swap ν (J ∪ G) P D]
  linarith only [h₁,h₂,h₃]

/-- Sites known before the set with number i is read. -/
def known (H : Finset Site) (A W : ℕ → Finset Site) (m i : ℕ) : Finset Site :=
  (H \ (range m).biUnion W) ∪ (range i).biUnion A

/-- Sites of the record that are read only after the set with number i. -/
def later (H : Finset Site) (A W : ℕ → Finset Site) (m i : ℕ) : Finset Site :=
  (H \ W i) \ known H A W m i

theorem telescope (hν : IsFreeBoundaryState betaChi ν)
    (hA : ∀ i < m, A i ⊆ H) (hW : ∀ i < m, A i ⊆ W i)
    (hs : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (A j) (W i)) :
    (∑ i ∈ range m, Layer.cmi ν (H \ W i) (A i) G) ≤
      Layer.cmi ν (H \ (range m).biUnion W) ((range m).biUnion A) G +
        ∑ i ∈ range m, Layer.cmi ν (known H A W m i ∪ G) (A i) (later H A W m i) := by
  rw [← chain,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hk : known H A W m i ⊆ H \ W i := by
    refine union_subset (sdiff_subset_sdiff (Subset.refl _) (subset_biUnion_of_mem W hi)) ?_
    refine biUnion_subset.mpr fun j hj => ?_
    have hj' := mem_range.mp hj
    exact subset_sdiff.mpr ⟨hA j (hj'.trans hi'),hs i hi' j (hj'.trans hi') hj'.ne'⟩
  have he : H \ W i = known H A W m i ∪ later H A W m i := (union_sdiff_of_subset hk).symm
  have hd : Disjoint (A i) (later H A W m i) :=
    disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (hW i hi' hx)
  rw [he]
  exact exchange hν hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift
end
