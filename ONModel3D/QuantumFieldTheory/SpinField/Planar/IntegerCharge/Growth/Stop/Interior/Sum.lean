module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Boundary.Scale
import Mathlib.Tactic.FieldSimp

/-! Summation of the two axial kernels in the deep region. The transverse
factor has an integrable singularity in each plane normal to the source
axis. In the other directions it is uniformly small near a face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior

open NonGaussian Threshold Bridge.Prediction Scaling.Endpoint
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : State} {R l m : ℕ} {y : Site}

local notation "A" => Lower.axialFactor * prefixMaximum ν R

private theorem step {n : ℕ} (hn : 1 ≤ n) :
    1 / power (n + 1) + 2 / √((n + 1 : ℕ) : ℝ) ≤ 2 / √(n : ℝ) := by
  have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  let x := √(n : ℝ)
  let y := √((n + 1 : ℕ) : ℝ)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ _))
  have hx' : 0 < x := Real.sqrt_pos.mpr hx
  have hy' : 0 < y := Real.sqrt_pos.mpr hy
  have hsq : y ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hy.le
  have he : 1 ≤ 2 * y * (y - x) := by
    have hs : x ^ 2 = (n : ℝ) := Real.sq_sqrt hx.le
    push_cast at hsq
    nlinarith only [hs, hsq, sq_nonneg (y - x)]
  have h : x ≤ 2 * ((n + 1 : ℕ) : ℝ) * (y - x) := by
    rw [← hsq]
    exact hxy.trans ((le_mul_of_one_le_right hy'.le he).trans_eq (by ring))
  change 1 / (((n + 1 : ℕ) : ℝ) * y) + 2 / y ≤ 2 / x
  field_simp
  linarith only [h]

/-- Telescoping the reciprocal square root removes the entire lower
cutoff without losing a logarithm. -/
theorem axial_tail (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (hl : 1 ≤ l)
    (hlm : l ≤ m) (hm : m ≤ 64 * R) :
    (∑ k ∈ Finset.range (m + 1), if l < k then axial ν k else 0) ≤
      2 * A / √(l : ℝ) := by
  have hA : 0 < A := mul_pos Lower.axialFactor_pos (zero_lt_one.trans_le (one_le_prefixMaximum hν hR))
  suffices (∑ k ∈ Finset.range (m + 1), if l < k then axial ν k else 0) +
      2 * A / √(m : ℝ) ≤ 2 * A / √(l : ℝ) from
    le_trans (le_add_of_nonneg_right (by positivity)) this
  induction m, hlm using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ
      (Finset.mem_range.mp hk)))), zero_add]
  | succ m hlm ih =>
    rw [Finset.sum_range_succ, ite_eq_left (Nat.lt_succ_of_le hlm), add_assoc]
    refine le_trans (add_le_add le_rfl ?_) (ih (by omega))
    calc
      _ ≤ A / power (m + 1) + 2 * A / √((m + 1 : ℕ) : ℝ) :=
        add_le_add (Lower.axial_bound hν hR (by omega) hm) le_rfl
      _ = A * (1 / power (m + 1) + 2 / √((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ A * (2 / √(m : ℝ)) := mul_le_mul_of_nonneg_left (step (hl.trans hlm)) hA.le
      _ = _ := by ring

def transverseTerm (ν : State) (l : ℕ) (y : Site) : ℝ :=
  if l < transverse y then axial ν (transverse y) else 0

theorem transverseTerm_nonneg (hν : IsFreeBoundaryState betaChi ν) (l : ℕ) (y : Site) :
    0 ≤ transverseTerm ν l y :=
  ite_nonneg (axial_nonneg hν _) le_rfl

theorem transverse_le (hy : y ∈ box R) : transverse y ≤ R := by
  have h₁ := (box_mem_iff _ _).mp hy 1
  have h₂ := (box_mem_iff _ _).mp hy 2
  unfold transverse
  omega

/-- A transverse square of radius k has at most four sides of length
2k+1 in each slice with fixed axial coordinate. -/
private theorem square_count {s : Finset Site} (hc : ∀ x ∈ s, ∀ y ∈ s, x 0 = y 0)
    (k : ℕ) (hk : 1 ≤ k) : (s.filter fun y => transverse y = k).card ≤ 12 * k := by
  let I := Finset.Icc (-(k : ℤ)) k
  let E := ({-(k : ℤ), (k : ℤ)} : Finset ℤ)
  have hI : I.card = 2 * k + 1 := by rw [Int.card_Icc]; omega
  have hE : E.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le (-(k : ℤ)) {(k : ℤ)}
  refine le_trans (b := (E ×ˢ I ∪ I ×ˢ E).card) ?_ ?_
  · refine Finset.card_le_card_of_injOn (fun y : Site => (y 1, y 2)) ?_ ?_
    · intro y hy
      have h := (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_product, E, I,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      unfold transverse at h
      omega
    · intro x hx y hy he
      have h0 := hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      funext i
      fin_cases i
      · exact h0
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
  · refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_product, hI]
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ hE) (Nat.mul_le_mul_left _ hE)).trans
      (by omega)

theorem transverse_slice (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (l : ℕ)
    {s : Finset Site} (hs : s ⊆ box R) (hc : ∀ x ∈ s, ∀ y ∈ s, x 0 = y 0) :
    (∑ y ∈ s, transverseTerm ν l y) ≤ 24 * A * √(R : ℝ) := by
  have hA : 0 < A := mul_pos Lower.axialFactor_pos (zero_lt_one.trans_le (one_le_prefixMaximum hν hR))
  have hm : ∀ y ∈ s, transverse y ∈ Finset.range (R + 1) := fun y hy =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (transverse_le (hs hy)))
  have hz : (∑ y ∈ s with transverse y = 0, transverseTerm ν l y) = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [transverseTerm, (Finset.mem_filter.mp hy).2, ite_eq_right (Nat.not_lt_zero _)]
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.sum_range_succ', hz, add_zero]
  calc
    _ ≤ ∑ k ∈ Finset.range R, 12 * A * (√((k : ℝ) + 1))⁻¹ := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkr : k + 1 ≤ R := Finset.mem_range.mp hk
      have hkp : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
      refine (Finset.sum_le_card_nsmul _ _ (axial ν (k + 1)) ?_).trans ?_
      · intro y hy
        rw [transverseTerm, (Finset.mem_filter.mp hy).2]
        split
        · exact le_rfl
        · exact axial_nonneg hν _
      rw [nsmul_eq_mul]
      refine (mul_le_mul (Nat.cast_le.mpr (square_count hc (k + 1) (by omega)))
        (Lower.axial_bound hν hR (by omega) (by omega)) (axial_nonneg hν _) (by positivity)).trans_eq ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, power, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      field_simp
    _ ≤ 12 * A * (2 * √(R : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sqrt_sum _) (by positivity)
    _ = _ := by ring

theorem transverse_sum (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (l : ℕ) :
    (∑ y ∈ box R, transverseTerm ν l y) ≤ 72 * A * power R := by
  have hA : 0 < A := mul_pos Lower.axialFactor_pos (zero_lt_one.trans_le (one_le_prefixMaximum hν hR))
  have hm : ∀ y ∈ box R, y 0 ∈ Finset.Icc (-(R : ℤ)) R := fun y hy =>
    Finset.mem_Icc.mpr ((box_mem_iff _ _).mp hy 0)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => y 0) hm]
  refine (Finset.sum_le_card_nsmul _ _ (24 * A * √(R : ℝ)) fun t _ => ?_).trans ?_
  · exact transverse_slice hν hR l (Finset.filter_subset _ _) fun x hx y hy =>
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have hc : ((Finset.Icc (-(R : ℤ)) R).card : ℝ) ≤ 3 * R := by
    rw [Int.card_Icc]
    exact_mod_cast (show ((R : ℤ) + 1 - -R).toNat ≤ 3 * R by omega)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by unfold power; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Interior
end
