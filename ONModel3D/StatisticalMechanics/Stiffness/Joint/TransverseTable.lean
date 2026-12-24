module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Basic
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.TransverseBound
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TestMul

/-! The finite table of values of a smooth vector test at the bond midpoints. Inner
products of tables are normalized sums, bounded by continuous seminorms uniformly in
the scale. An increment of the table is the table of a small translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

/-- Translations by at most one unit change the seminorm by a bounded factor. -/
theorem sampleNorm_shift_le {z : Point 2} (hz : ‖z‖ ≤ 1) (f : RealTest) :
    sampleNorm (shiftProbe z f) ≤ 9 * sampleNorm f := by
  have he (g : RealTest) : sampleNorm g = SchwartzMap.seminorm ℝ 0 0 (directionTest unit g) +
      SchwartzMap.seminorm ℝ 4 0 (directionTest unit g) := rfl
  let p := SchwartzMap.seminorm ℝ 0 0 (directionTest unit f)
  let q := SchwartzMap.seminorm ℝ 4 0 (directionTest unit f)
  have hp : 0 ≤ p := apply_nonneg _ _
  have hq : 0 ≤ q := apply_nonneg _ _
  have h0 (y : Point 2) : |f y| ≤ p := by
    rw [← norm_unit]
    exact SchwartzMap.norm_le_seminorm ℝ _ _
  have h4 (y : Point 2) : ‖y‖ ^ 4 * |f y| ≤ q := by
    rw [← norm_unit]
    exact SchwartzMap.norm_pow_mul_le_seminorm ℝ _ 4 _
  have h1 : SchwartzMap.seminorm ℝ 0 0 (directionTest unit (shiftProbe z f)) ≤ p := by
    refine SchwartzMap.seminorm_le_bound ℝ 0 0 _ hp fun y => ?_
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, norm_unit, shiftProbe_apply]
    exact h0 _
  have h2 : SchwartzMap.seminorm ℝ 4 0 (directionTest unit (shiftProbe z f)) ≤ 8 * q + 8 * p := by
    refine SchwartzMap.seminorm_le_bound ℝ 4 0 _ (by positivity) fun y => ?_
    rw [norm_iteratedFDeriv_zero, norm_unit, shiftProbe_apply]
    have hn : ‖y‖ ≤ ‖y - z‖ + 1 := (norm_le_norm_sub_add y z).trans (by gcongr)
    have hb : ‖y‖ ^ 4 ≤ 8 * ‖y - z‖ ^ 4 + 8 := by
      refine (pow_le_pow_left₀ (norm_nonneg y) hn 4).trans ?_
      have := add_pow_le (norm_nonneg (y - z)) zero_le_one 4
      norm_num at this
      linarith only [this]
    have h3 := mul_le_mul_of_nonneg_right hb (abs_nonneg (f (y - z)))
    linarith only [h3, h0 (y - z), h4 (y - z)]
  rw [he, he]
  change _ ≤ 9 * (p + q)
  linarith only [h1, h2, hp, hq]

theorem norm_half_le {r : Scale} (hr : 1 ≤ r.val) (i : Fin 3) : ‖half r i‖ ≤ 1 := by
  have hp : 0 < 2 * r.val := by linarith
  rw [half, norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg (inv_pos.mpr hp).le]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Uniform bound for the normalized sums over bond midpoints. -/
theorem sum_abs_bond_le {r : Scale} (hr : 1 ≤ r.val) (i : Fin 3) (f : RealTest)
    (S : Finset Site) : ∑ x ∈ S, |f (bondPoint r i x)| ≤
      9 * sampleConstant * r.val ^ 3 * sampleNorm f := by
  simp only [← bondTest_sample]
  refine (sum_abs_sample_le hr (bondTest r i f) S).trans ?_
  have h := sampleNorm_shift_le (z := -half r i) (by rw [norm_neg]; exact norm_half_le hr i) f
  have hc : 0 ≤ sampleConstant * r.val ^ 3 :=
    mul_nonneg sampleConstant_pos.le (pow_nonneg r.property.le 3)
  exact (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)

/-- The values of a compact vector test at the midpoints, with the current scaling. -/
def weight (r : Scale) (u : Fin 3 → RealTest) (hu : Compact u) : Weight := fun i =>
  Finsupp.onFinset (finite_bond (hu i) r i).toFinset
    (fun x => r.val ^ (-(3:ℝ)/2) * u i (bondPoint r i x)) fun x hx => by
      rw [Set.Finite.mem_toFinset]
      exact right_ne_zero_of_mul hx

theorem weight_apply (r : Scale) (u : Fin 3 → RealTest) (hu : Compact u) (i : Fin 3) (x : Site) :
    weight r u hu i x = r.val ^ (-(3:ℝ)/2) * u i (bondPoint r i x) := rfl

theorem weight_sub (r : Scale) {u v : Fin 3 → RealTest} (hu : Compact u) (hv : Compact v)
    (h : Compact (u - v)) : weight r (u - v) h = weight r u hu - weight r v hv := by
  funext i
  ext x
  change _ * (u i (bondPoint r i x) - v i (bondPoint r i x)) = _ - _
  rw [weight_apply, weight_apply]
  ring

theorem scale_mul_self (r : Scale) : r.val ^ (-(3:ℝ)/2) * r.val ^ (-(3:ℝ)/2) = (r.val⁻¹) ^ 3 := by
  rw [← Real.rpow_add r.property, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg r.property.le]
  norm_num

theorem weightPair_eq (r : Scale) {u v : Fin 3 → RealTest} (hu : Compact u) (hv : Compact v) :
    weightPair (weight r u hu) (weight r v hv) =
      ∑ i, ∑' x : Site, (r.val⁻¹) ^ 3 * testMul (u i) (v i) (bondPoint r i x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum, tsum_eq_sum (s := (weight r u hu i).support) fun x hx => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [weight_apply, weight_apply, testMul_apply, ← scale_mul_self]
    ring
  · have h := Finsupp.notMem_support_iff.mp hx
    rw [weight_apply] at h
    have h1 : u i (bondPoint r i x) = 0 :=
      (mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos r.property _).ne'
    rw [testMul_apply, h1, zero_mul, mul_zero]

theorem abs_weightPair_le {r : Scale} (hr : 1 ≤ r.val) {u v : Fin 3 → RealTest} (hu : Compact u)
    (hv : Compact v) : |weightPair (weight r u hu) (weight r v hv)| ≤
      9 * sampleConstant * ∑ i, sampleNorm (u i) * sampleNorm (v i) := by
  rw [weightPair, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (x : Site) : |weight r u hu i x * weight r v hv i x| ≤
      (r.val⁻¹) ^ 3 * sampleNorm (u i) * |v i (bondPoint r i x)| := by
    rw [weight_apply, weight_apply, mul_mul_mul_comm, scale_mul_self, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr r.property.le) 3), mul_assoc]
    gcongr
    exact abs_le_sampleNorm _ _
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [← Finset.mul_sum]
  have hp := r.property.ne'
  refine (mul_le_mul_of_nonneg_left (sum_abs_bond_le hr i (v i) _) (mul_nonneg
    (pow_nonneg (inv_nonneg.mpr r.property.le) 3) (apply_nonneg _ _))).trans_eq ?_
  field_simp

theorem total_eq (A : Weight) : total A = weightPair A A :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sq _

/-- An increment of a table is the table of a small translation. -/
theorem increment_weight (r : Scale) {u : Fin 3 → RealTest} (hu : Compact u) (l : Fin 3)
    (h : Compact fun i => shiftProbe (r.val⁻¹ • (Pi.single l 1 : Point 2)) (u i) - u i) (i : Fin 3) :
    increment (weight r u hu i) l = weight r _ h i := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, x = y + Pi.single l 1 := ⟨x - Pi.single l 1, (sub_add_cancel _ _).symm⟩
  have hm := Finsupp.mapDomain_apply_of_injective (add_left_injective (Pi.single l 1 : Site))
    (weight r u hu i) y
  rw [increment, Finsupp.sub_apply]
  refine (congrArg (· - _) hm).trans ?_
  rw [weight_apply, weight_apply, weight_apply, sub_apply, shiftProbe_apply, mul_sub]
  congr 4
  funext j
  by_cases hj : j = l
  · subst j
    simp [bondPoint, samplePoint, div_eq_mul_inv]
    ring
  · simp [bondPoint, samplePoint, hj]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse
end
