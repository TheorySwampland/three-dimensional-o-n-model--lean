module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transfer

/-! A finite maximum selects a new record on the original rows. The
normalization keeps its doubled prediction positive and controls every
fixed earlier wall, without limits of infinite tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity

open Critical.Interaction Filter
open scoped Topology

open Mode (power power_pos power_add)

variable {m C : ℝ → ℝ → ℝ} {D p r : ℝ} {k N n : ℕ}

structure Selected (m : ℝ → ℝ → ℝ) (p r : ℝ) (k : ℕ) (z : ℝ) : Prop where
  positive : 0 < z
  doubled : z * m r (2 * (2^k * r)) = (power p 1)⁻¹
  back : ∀ l ≤ k, z * m r (((2:ℝ)^l)⁻¹ * (2^k * r)) ≤ power p l

private theorem normalize (hp : 0 < power p (k+1) * m r (2^(k+1) * r))
    (hm : ∀ j ≤ k, power p j * m r (2^j * r) ≤ power p (k+1) * m r (2^(k+1) * r)) :
    ∃ z, Selected m p r k z := by
  let B := power p (k+1) * m r (2^(k+1)*r)
  have hB : 0 < B := hp
  refine ⟨power p k / B,div_pos (power_pos ..) hp,?_,?_⟩
  · have he : m r (2^(k+1) * r) ≠ 0 :=
      (pos_of_mul_pos_right hp (power_pos ..).le).ne'
    have hk := power_pos p k
    have h₁ := power_pos p 1
    unfold B
    rw [← mul_assoc (2:ℝ), ← pow_succ', power_add]
    field_simp
  · intro l hl
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' hl
    have ht := hm j (by omega)
    rw [show ((2:ℝ)^l)⁻¹ * (2^k * r) = 2^j * r by
      rw [hj, Nat.add_comm j l, pow_add, mul_assoc, inv_mul_cancel_left₀ (by positivity)]]
    rw [div_mul_eq_mul_div, div_le_iff₀ hB, hj, power_add, mul_comm (power p j), mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (power_pos ..).le

theorem threshold (D p : ℝ) (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ j ≤ n, power p j * D ≤ B := by
  obtain ⟨j,_,h⟩ := (Finset.range (n+1)).exists_max_image (fun j => power p j * D)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨max 0 (power p j * D),le_max_left ..,fun i hi =>
    (h i (Finset.mem_range.mpr (by omega))).trans (le_max_right ..)⟩

theorem select (hD : 0 < D) (hw : WallBound m D)
    (hc : ∀ r, 1 ≤ r → ∀ s, r ≤ s → C r s ≤ D * m r s)
    {B : ℝ} (hb : 0 ≤ B) (hB : ∀ j ≤ n, power p j * D ≤ B)
    (hr : 1 ≤ r) (hN : D * B < power p N * C r (2^N * r)) :
    ∃ k, n ≤ k ∧ k < N ∧ ∃ z, Selected m p r k z := by
  have hrs (j : ℕ) : r ≤ 2^j * r :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ one_le_two)
  let F (j : ℕ) := power p j * m r (2^j * r)
  obtain ⟨j,hj,hmax⟩ := (Finset.range (N+1)).exists_max_image F
    ⟨N, Finset.mem_range.mpr (by omega)⟩
  have hlt : B < F j := by
    refine lt_of_mul_lt_mul_left ?_ hD.le
    calc
      D * B < power p N * C r (2^N * r) := hN
      _ ≤ power p N * (D * m r (2^N * r)) :=
        mul_le_mul_of_nonneg_left (hc r hr _ (hrs N)) (power_pos ..).le
      _ = D * F N := mul_left_comm ..
      _ ≤ D * F j := mul_le_mul_of_nonneg_left (hmax N (Finset.mem_range.mpr (by omega))) hD.le
  have hnj : n < j := lt_of_not_ge fun hle =>
    hlt.not_ge ((mul_le_mul_of_nonneg_left (hw r hr _ (hrs j)).2
      (power_pos p j).le).trans (hB j hle))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Finset.mem_range] at hj
  refine ⟨k,by omega,by omega,normalize (hb.trans_lt hlt) (fun i hi => ?_)⟩
  exact hmax i (Finset.mem_range.mpr (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Continuity
end
