module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Volume

/-! Successive finite records have additive information costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam

open Finset Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Arm.Opening.Guard (release successive swap)
open Stress.Fixed.Construction.Displacement
local notation "cost" => Report.Layer.cmi
open Stress.Fixed.Gap.Report (Test)
open Cell (information)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J K Q : Finset Site}
    {F : SpinConfiguration 2 → ℝ} {ε : ℝ}

def gap (ν : ProbabilityMeasure (SpinConfiguration 2))
    (J : Finset Site) (Q : Set Site) (F : SpinConfiguration 2 → ℝ) : ℝ :=
  ∫ σ, (ν.toMeasure[F | information ((J : Set Site) ∪ Q)] σ -
    ν.toMeasure[F | information (J : Set Site)] σ)^2 ∂ν.toMeasure

theorem conditional_le_joint (hν : IsFreeBoundaryState betaChi ν)
    (h : Disjoint Q (J ∪ K)) : cost ν J K Q ≤ cost ν ∅ Q (J ∪ K) := by
  rw [swap ν J K Q]
  have he := release (A := ∅) hν (show K ⊆ J ∪ K from subset_union_right)
    (show J \ ∅ ⊆ J ∪ K by simpa only [sdiff_empty] using (subset_union_left : J ⊆ J ∪ K)) h
  simpa only [inter_empty] using he

theorem gap_of_cost (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint K Q)
    (hF : Test F 1) (hdep : DependsOn F (K : Set Site)) (h : cost ν J K Q ≤ ε/2) :
    gap ν J (Q : Set Site) F ≤ ε := by
  have hGap := Remote.finite_gap (J := J) hν hd hF hdep
  rw [Finset.coe_union] at hGap
  exact hGap.trans (by linarith only [h])

theorem add_record (ν : ProbabilityMeasure (SpinConfiguration 2)) (J K P Q : Finset Site) :
    cost ν J K (P ∪ Q) = cost ν J K P + cost ν (J ∪ P) K Q := by
  rw [swap ν J K (P ∪ Q),successive ν J P Q K,swap ν J P K,swap ν (J ∪ P) Q K]

def earlier (P : ℕ → Finset Site) (n : ℕ) : Finset Site :=
  (range n).biUnion P

theorem earlier_succ (P : ℕ → Finset Site) (n : ℕ) : earlier P (n+1) = earlier P n ∪ P n := by
  rw [earlier,Finset.range_add_one,biUnion_insert,union_comm,earlier]

theorem sum_record (ν : ProbabilityMeasure (SpinConfiguration 2)) (J K : Finset Site)
    (P : ℕ → Finset Site) (n : ℕ) :
    cost ν J K (earlier P n) =
      ∑ i ∈ range n, cost ν (J ∪ earlier P i) K (P i) := by
  induction n with
  | zero => simp [earlier,Report.Layer.cmi]
  | succ n ih => rw [earlier_succ,add_record,ih,Finset.sum_range_succ]

theorem gap_of_pieces (hν : IsFreeBoundaryState betaChi ν)
    (hF : Test F 1) (hdep : DependsOn F (K : Set Site)) {P : ℕ → Finset Site} {n : ℕ}
    (hd : ∀ i < n, Disjoint K (P i)) {d : ℕ → ℝ}
    (hC : ∀ i < n, cost ν (J ∪ earlier P i) K (P i) ≤ d i) :
    gap ν J (earlier P n : Set Site) F ≤ 2 * ∑ i ∈ range n, d i := by
  have hs : Disjoint K (earlier P n) := Finset.disjoint_left.mpr fun i hi hu => by
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hd j (Finset.mem_range.mp hj)) hi hij
  have h := Remote.finite_gap (J := J) hν hs hF hdep
  rw [Finset.coe_union,sum_record] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => hC i (mem_range.mp hi)) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Seam
end
