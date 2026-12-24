module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Window
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Scale

/-! The two cases in which the copy produced by the auxiliary exchange
can still have as many double charges as the input. Both are controlled
by local window estimates, without an inductive hypothesis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)
open XY (evaluation)
open Bridge.Arm (labels_cons labels_nil)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem single_value (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (x : Site) (b : Slot) :
    value ν s [x] [] [] [b,.window x] =
      (avg s b fun v => (∑ u ∈ box s, Bridge.fourPoint ν x x v (x+u)) / (box s).card) := by
  have h (v u : Site) : corr ν (evaluation x ^ 2 / (evaluation v * evaluation u)) =
      Bridge.fourPoint ν x x v u := by rw [sq]; rfl
  simp only [value, reading, sample_cons, sample_nil, avg_window, doubles, labels_cons,
    labels_nil, mul_one, div_one, h]

theorem single_bound (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s → ∀ x : Site, ∀ b : Slot, Apart s (.fixed x) b →
      value ν s [x] [] [] [b,.window x] ≤ K * magnetic ν s * Real.sqrt (harmonic ν s) := by
  obtain ⟨A,hA,ha⟩ := shifted_leg hν 1
  obtain ⟨B,hB,hb⟩ := two_averages hν
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left _ _),fun s hs x b h => ?_⟩
  rw [single_value]
  have hv := volume_pos s
  have hx := Threshold.boxSum_pos hν s
  cases b with
  | fixed y =>
    rw [avg_fixed,div_le_iff₀ hv]
    refine (ha s hs x y x (by rw [Nat.cast_one,one_mul]; exact h)).trans ?_
    calc
      _ ≤ max A B * boxSum ν s * Real.sqrt (harmonic ν s) := by gcongr; exact le_max_left _ _
      _ = _ := by unfold magnetic; field_simp
  | window p =>
    rw [avg_window, ← Finset.sum_div, div_le_iff₀ hv, div_le_iff₀ hv]
    refine (hb s hs x p).trans ?_
    calc
      _ ≤ max A B * (box s).card * boxSum ν s * Real.sqrt (harmonic ν s) :=
        by gcongr; exact le_max_right _ _
      _ = _ := by unfold magnetic; field_simp

private theorem reflected_double (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s →
      Reflection.squareBound ν (2*s) ≤ K * (box s).card * boxSum ν s * harmonic ν s := by
  obtain ⟨A,hA,ha⟩ := variance_seven hν
  obtain ⟨B,hB,hb⟩ := enlarged_variance hν
  have hm := Macro.averageConstant_pos
  refine ⟨Macro.averageConstant * A * B * 1001, by positivity, fun s hs => ?_⟩
  have hc : harmonic ν (2*s) ≤ 1001 * harmonic ν s := by
    rw [harmonic,harmonic,← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (Charge.mass_doubling hν s) (volume_pos _).le).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Charge.mass_pos hν s).le)
      (volume_pos s) (Nat.cast_le.mpr (Finset.card_le_card (Critical.Cut.box_subset (by omega))))
  have hv := (ha (2*s) (by omega) _ le_rfl).trans
    (mul_le_mul_of_nonneg_left (hb s hs (2*s) (by omega)) hA.le)
  have hx := Threshold.boxSum_pos hν s
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hv hm.le) hc
    (harmonic_pos hν _).le (by positivity)).trans_eq (by ring)

private theorem double_value (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ)
    (x y : Site) :
    value ν s [x] [y] [.window y] [.window x] =
      (∑ u ∈ box s, ∑ v ∈ box s, mixed ν x y (y+v) (x+u)) / (box s).card / (box s).card := by
  have he (v u : Site) :
      corr ν ((evaluation x / evaluation y)^2 * evaluation v / evaluation u) =
      mixed ν x y v u := by rw [div_pow,mul_div_assoc]; rfl
  simp only [value,reading,sample_cons,sample_nil,avg_window,doubles,labels_cons,labels_nil,
    mul_one,he,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem double_bound (hν : IsFreeBoundaryState β ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℕ, 0 < s → ∀ x y : Site, Far (2*s) x y →
      value ν s [x] [y] [.window y] [.window x] ≤ K * magnetic ν s * harmonic ν s := by
  obtain ⟨K,hK,h⟩ := reflected_double hν
  refine ⟨K,hK,fun s hs x y hf => ?_⟩
  obtain ⟨i,hi⟩ := exists_dist_eq_coord y x
  have hl : 2*s ≤ (y i-x i).natAbs := by
    unfold Far at hf
    rw [dist_comm, hi, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast] at hf
    exact_mod_cast hf
  let D := fun z : Site => (box s).image (z+·)
  have hd (z : Site) (u : Site) (hu : u ∈ D z) : u-z ∈ box (2*s/2) := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    rwa [add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  have ht := (Reflection.two_windows hν i hl (hd x) (hd y)).trans (h s hs)
  unfold D at ht
  rw [Finset.sum_image (add_right_injective x).injOn] at ht
  simp_rw [Finset.sum_image (add_right_injective y).injOn] at ht
  have hv := volume_pos s
  rw [double_value, div_le_iff₀ hv, div_le_iff₀ hv]
  exact ht.trans_eq (by unfold magnetic; field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label
