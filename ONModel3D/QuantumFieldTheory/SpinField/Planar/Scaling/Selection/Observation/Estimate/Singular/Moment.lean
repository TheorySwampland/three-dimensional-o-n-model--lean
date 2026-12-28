module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! A first inverse-distance moment of the true two-point function.
Splitting off a sufficiently small concentric box makes its cost a
strict contraction whenever the susceptibility exponent exceeds one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular

open Critical NonGaussian MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B δ q : ℝ}

private theorem fraction (hδ : 1 < δ) (hB : 0 < B) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ B * q ^ (δ - 1) ≤ 1 / 2 := by
  let r := (1 / 2 : ℝ) / (B + 1)
  have hr : 0 < r := by unfold r; positivity
  have ht := sub_pos.mpr hδ
  refine ⟨r ^ (δ - 1)⁻¹, Real.rpow_pos_of_pos hr _, Real.rpow_lt_one hr.le ?_
    (inv_pos.mpr ht), ?_⟩
  · exact (div_lt_one (by positivity : 0 < B + 1)).mpr (by linarith)
  rw [← Real.rpow_mul hr.le, inv_mul_cancel₀ ht.ne', Real.rpow_one]
  unfold r
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

private theorem small_box (hν : IsFreeBoundaryState betaChi ν) (hδ : 1 < δ) (hB : 0 < B)
    (hq : B * q ^ (δ - 1) ≤ 1 / 2) {R k : ℕ} (hr : Charge.Regular (boxSum ν) δ B R)
    (hk : 0 < k) (hkR : k ≤ R) (hf : (k : ℝ) ≤ q * R) :
    boxSum ν k ≤ (k : ℝ) / R * (1 / 2) * boxSum ν R := by
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkR)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let x := (k : ℝ) / R
  have hx : 0 < x := div_pos hk' hR
  have hs : B * x ^ (δ - 1) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le ((div_le_iff₀ hR).mpr hf)
      (sub_nonneg.mpr hδ.le)) hB.le).trans hq
  refine (hr k hk hkR).trans (mul_le_mul_of_nonneg_right ?_ (Threshold.boxSum_pos hν R).le)
  change B * x ^ δ ≤ x * (1 / 2)
  rw [show x ^ δ = x * x ^ (δ - 1) by
    rw [mul_comm, ← Real.rpow_add_one hx.ne', sub_add_cancel]]
  exact (mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left hs hx.le)

private theorem outer (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q)
    {R : ℕ} {S : Finset Site} (hS : S ⊆ box R) (h : ∀ d ∈ S, q * R ≤ 1 + ‖d‖) :
    ∑ d ∈ S, (R : ℝ) * contactWeight d * twoPoint ν d ≤ q⁻¹ * boxSum ν R := by
  have hb : (∑ d ∈ S, twoPoint ν d) ≤ boxSum ν R :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun d _ _ => Threshold.twoPoint_nonneg hν d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hq).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_ (Threshold.twoPoint_nonneg hν d)
  rw [contactWeight, ← div_eq_mul_inv, div_le_iff₀ (by positivity), le_inv_mul_iff₀ hq]
  exact h d hd

theorem moment (hν : IsFreeBoundaryState betaChi ν) (hδ : 1 < δ) (hB : 0 < B)
    (hr : ∀ R, Charge.Regular (boxSum ν) δ B R) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
      ∑ d ∈ box R, (R : ℝ) * contactWeight d * twoPoint ν d ≤ C * boxSum ν R := by
  obtain ⟨q, hq, hq', hc⟩ := fraction hδ hB
  refine ⟨2 * q⁻¹, by positivity, fun R => ?_⟩
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    let k := ⌊q * R⌋₊
    have hk : (k : ℝ) ≤ q * R := Nat.floor_le (by positivity)
    have hu : q * R < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpos := Threshold.boxSum_pos hν R
    by_cases hk' : k = 0
    · rw [hk', Nat.cast_zero, zero_add] at hu
      exact (outer hν hq (Finset.Subset.refl _) fun d _ =>
        hu.le.trans (le_add_of_nonneg_right (norm_nonneg d))).trans
          (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (inv_pos.mpr hq).le one_le_two) hpos.le)
    have hk0 := Nat.pos_of_ne_zero hk'
    have hk1 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hR : 0 < (R : ℝ) := pos_of_mul_pos_right (hk1.trans_le hk) hq.le
    have hkR : k < R := Nat.cast_lt.mp (hk.trans_lt (mul_lt_of_lt_one_left hR hq'))
    have hi := small_box hν hδ hB hc (hr R) hk0 hkR.le hk
    have h₁ : (∑ d ∈ box k, (R : ℝ) * contactWeight d * twoPoint ν d) ≤ q⁻¹ * boxSum ν R := by
      calc
        _ = ((R : ℝ) / k) * ∑ d ∈ box k, (k : ℝ) * contactWeight d * twoPoint ν d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          field_simp
        _ ≤ ((R : ℝ) / k) * ((2 * q⁻¹) * ((k : ℝ) / R * (1 / 2) * boxSum ν R)) :=
          mul_le_mul_of_nonneg_left ((ih k hkR).trans (mul_le_mul_of_nonneg_left hi
            (by positivity))) (by positivity)
        _ = _ := by field_simp
    have h₂ := outer hν hq (show box R \ box k ⊆ box R from Finset.sdiff_subset)
      (fun d hd => by
        have hd' := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hd).2)
        linarith only [hu, hd'])
    rw [← Finset.sum_sdiff (Cut.box_subset hkR.le)]
    exact (add_le_add h₂ h₁).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular
