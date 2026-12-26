module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Probe.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Probe.Cost

/-! Divide each insertion by the separate ring vacua. The probe unit
and the normalization cost work for every subfamily, including the
empty one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open NonGaussian
open Free (Dose Legs edge)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η r C : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {P N : Legs} {D : Set Site}
    (h : Ordered ν f A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Test ν f A B a b P N D r) (s : Finset K) {i j k : Site}

include h hν ht

theorem single_le (hi : i ∈ D) :
    |measure ν f s P N (Probe.single i)| ≤ testCost T P N a b * testUnit T r ^ 2 := by
  have hv := vacuum_pos ν f s
  rw [measure, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  exact ((h.frame hν ht s).single_le hν hi).trans
    ((mul_le_mul_of_nonneg_right (h.test_cost hν ht.toAccess s) (sq_nonneg _)).trans_eq
      (mul_right_comm _ _ _))

theorem pair_le (hi : i ∈ D) (hj : j ∈ D) :
    measure ν f s P N (Response.physicalPair (edge ν i j) i j) ≤
      testCost T P N a b * (edge ν i j + testUnit T r ^ 2) * testUnit T r ^ 2 := by
  have he : 0 ≤ edge ν i j := Threshold.twoPoint_nonneg hν _
  rw [measure, div_le_iff₀ (vacuum_pos ν f s)]
  exact ((h.frame hν ht s).pair_le hν hi hj).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.test_cost hν ht.toAccess s)
      (add_nonneg he (sq_nonneg _))) (sq_nonneg _)).trans_eq (by ac_rfl))

theorem triple_le (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D) (hC : 0 ≤ C)
    (hij : edge ν i j ≤ C) (hik : edge ν i k ≤ C) (hjk : edge ν j k ≤ C) :
    measure ν f s P N (Free.triple i j k) ≤
      testCost T P N a b * (C + testUnit T r ^ 2) ^ 3 := by
  rw [measure, div_le_iff₀ (vacuum_pos ν f s)]
  exact ((h.frame hν ht s).triple_le hν hi hj hk hC hij hik hjk).trans
    ((mul_le_mul_of_nonneg_right (h.test_cost hν ht.toAccess s)
      (pow_nonneg (add_nonneg hC (sq_nonneg _)) 3)).trans_eq (mul_right_comm _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered
