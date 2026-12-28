module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Table

/-! Replace one hit by an actual occupation mark while keeping the
other word fixed. The test may depend on both words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open scoped ENNReal Classical

variable {N : ℕ} {r K : ℝ} {Z : Finset Site}

theorem Table.slice (W T : Table N) (F : Leg N → Leg N → Prop) :
    W.jointRaw T F = ∑' u, W.value u * T.raw (F u) := by
  simp only [Table.jointRaw,Table.raw,← ENNReal.tsum_mul_left,mul_ite,mul_zero]

theorem Table.read_scale (T : Table N) (P : Leg N → Prop) (hr : 0 ≤ r) :
    ENNReal.ofReal (r * T.read P) = ENNReal.ofReal r * T.raw P := by
  rw [ENNReal.ofReal_mul hr,Table.read,ENNReal.ofReal_toReal (T.raw_finite _)]

theorem Table.joint_scale (W T : Table N) (F : Leg N → Leg N → Prop) (hr : 0 ≤ r) :
    ENNReal.ofReal (r * W.joint T F) = ENNReal.ofReal r * W.jointRaw T F := by
  rw [ENNReal.ofReal_mul hr,Table.joint,ENNReal.ofReal_toReal (W.joint_finite T _)]

theorem Table.replace (W T : Table N) (M : Site → Table N)
    (F : Leg N → Leg N → Prop) (G : Site → Leg N → Leg N → Prop)
    (hr : 0 ≤ r) (hK : 0 ≤ K)
    (h : ∀ u, r * T.read (F u) ≤ K * ∑ x ∈ Z, (M x).read (G x u)) :
    r * W.joint T F ≤ K * ∑ x ∈ Z, W.joint (M x) (G x) := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hK (Finset.sum_nonneg fun _ _ => Table.joint_nonneg ..))).mp
  rw [Table.joint_scale W T F hr,Table.slice,Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hK (Table.joint_nonneg ..))]
  simp only [Table.joint_scale _ _ _ hK,Table.slice,← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun u => ?_
  have hu := ENNReal.ofReal_le_ofReal (h u)
  rw [Table.read_scale _ _ hr,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => mul_nonneg hK (Table.read_nonneg ..))] at hu
  simp only [Table.read_scale _ _ hK] at hu
  rw [mul_left_comm]
  refine (mul_le_mul_right hu _).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- Count a pair once for each possible center. -/
theorem Table.multiple (W T : Table N) {F : Leg N → Leg N → Prop}
    {G : Site → Leg N → Leg N → Prop} {m : ℕ}
    (h : ∀ u v, F u v → m ≤ (Z.filter fun z => G z u v).card) :
    (m:ℝ) * W.joint T F ≤ ∑ z ∈ Z, W.joint T (G z) := by
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => Table.joint_nonneg ..)).mp
  rw [Table.joint_scale _ _ _ (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Table.joint_nonneg ..)]
  simp only [Table.joint,ENNReal.ofReal_toReal (W.joint_finite T _)]
  simp only [Table.jointRaw,
    ← ENNReal.tsum_mul_left,← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun u => tsum_le_tsum fun v => ?_
  split
  · rename_i hf
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (Nat.cast_le.mpr (h u v hf)) _
  · rw [mul_zero]; exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
