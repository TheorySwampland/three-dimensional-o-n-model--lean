module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The critical unit frozen at the scale of heating. It bounds the bond of
every row at every radius, and its cube weight is almost increasing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (Row prediction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

/-- The critical unit up to the scale n and its value at n beyond. -/
def frozen (ν : ProbabilityMeasure (SpinConfiguration 2)) (n h : ℕ) : ℝ := Unit.p ν (min h n)

theorem frozen_pos (hν : IsFreeBoundaryState betaChi ν) (n h : ℕ) : 0 < frozen ν n h :=
  Unit.p_pos hν _

/-- The power law of the frozen unit toward smaller radii. -/
theorem frozen_ratio {a C : ℝ} (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a) (hC : 1 ≤ C)
    (hu : ∀ r R : ℕ, 0 < r → r ≤ R → Unit.p ν r ≤ C * ((R:ℝ)/r)^a * Unit.p ν R) {n h L : ℕ}
    (hn : 0 < n) (hh : 0 < h) (hL : h ≤ L) :
    frozen ν n h ≤ C * ((L:ℝ)/h)^a * frozen ν n L := by
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hm : 0 < min h n := lt_min hh hn
  have hP := Unit.p_pos hν (min L n)
  refine (hu _ _ hm (min_le_min_right n hL)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ ha) (by linarith only [hC])) hP.le)
  rcases le_total h n with h₁ | h₁
  · rw [min_eq_left h₁]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hh'.le
  rw [min_eq_right h₁,min_eq_right (h₁.trans hL),div_self (Nat.cast_ne_zero.mpr hn.ne')]
  exact (one_le_div hh').mpr (Nat.cast_le.mpr hL)

/-- The cube weight. -/
theorem frozen_cube {a C : ℝ} (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a) (ha' : a ≤ 3)
    (hC : 1 ≤ C) (hu : ∀ r R : ℕ, 0 < r → r ≤ R → Unit.p ν r ≤ C * ((R:ℝ)/r)^a * Unit.p ν R)
    {n h L : ℕ} (hn : 0 < n) (hh : 0 < h) (hL : h ≤ L) :
    (h:ℝ)^3 * frozen ν n h ≤ C * ((L:ℝ)^3 * frozen ν n L) := by
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hL' : (0:ℝ) < L := hh'.trans_le (Nat.cast_le.mpr hL)
  have hP := frozen_pos hν n L
  refine (mul_le_mul_of_nonneg_left (frozen_ratio hν ha hC hu hn hh hL) (by positivity)).trans ?_
  have h₁ : ((L:ℝ)/h)^a ≤ ((L:ℝ)/h)^3 := by
    have := Real.rpow_le_rpow_of_exponent_le ((one_le_div hh').mpr (Nat.cast_le.mpr hL)) ha'
    refine this.trans_eq ?_
    exact_mod_cast Real.rpow_natCast ((L:ℝ)/h) 3
  calc
    _ = C * ((h:ℝ)^3 * ((L:ℝ)/h)^a) * frozen ν n L := by ring
    _ ≤ C * ((h:ℝ)^3 * ((L:ℝ)/h)^3) * frozen ν n L := by gcongr
    _ = _ := by field_simp

/-- The bond of a row at every radius. -/
theorem bond_frozen (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    {k₁ T : ℝ} {k₀ : ℕ} (hk : 0 < k₁) (hf : Dose.Transport.Flow ν k₀ k₁) (hT : 0 ≤ T) :
    ∃ N : ℝ, 0 < N ∧ ∀ n : ℕ, 0 < n → ∀ t ∈ Set.Icc 0 T,
      ∀ μ : ProbabilityMeasure (SpinConfiguration 2), Row (temperature betaChi (Unit.T ν) n t) μ →
      ∀ (d : Fin 3) (h : ℕ), 1 ≤ h →
        prediction (temperature betaChi (Unit.T ν) n t) (centered μ d) h ≤ N * frozen ν n h := by
  obtain ⟨a,C,ha,_,hC,hu⟩ := unit_ratio hν hp hb
  obtain ⟨G,hG,hnest⟩ := Detect.nested Current.bounded_twist
  obtain ⟨N,κ,hN,hκ,hκ',hbd⟩ := bond_bound hν hp hb hk hf hT
  obtain ⟨m₀,hm₀⟩ := exists_nat_ge (1/κ)
  have hP (j) := Unit.p_pos hν j
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  let N₁ := G * N * (C * (2/κ)^a)
  let N₂ := 2 / Unit.p ν m₀
  have hN₁ : 0 < N₁ := by unfold N₁; positivity
  have hN₂ : 0 < N₂ := div_pos zero_lt_two (hP _)
  refine ⟨N + N₁ + N₂,by positivity,fun n hn t ht μ hμ d h hh => ?_⟩
  have hF := frozen_pos hν n h
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hκn : κ * n ≤ n := mul_le_of_le_one_left hn'.le hκ'
  rcases le_or_gt (h:ℝ) (κ*n) with h₁ | h₁
  · have he : frozen ν n h = Unit.p ν h := by
      rw [frozen,min_eq_left (Nat.cast_le.mp (h₁.trans hκn))]
    refine (hbd n t ht μ hμ d h hh h₁).trans ?_
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by linarith only [hN₁,hN₂]) hF.le
  rcases le_or_gt 1 (κ*n) with h₂ | h₂
  · let m := ⌊κ*n⌋₊
    have hm : (m:ℝ) ≤ κ*n := Nat.floor_le (by positivity)
    have hm₁ : 1 ≤ m := Nat.le_floor (by exact_mod_cast h₂)
    have hm₂ : κ*n < m + 1 := Nat.lt_floor_add_one _
    have hm₃ : (1:ℝ) ≤ m := by exact_mod_cast hm₁
    have hmh : m ≤ h := Nat.cast_le.mp (hm.trans h₁.le)
    have hmn : m ≤ n := Nat.cast_le.mp (hm.trans hκn)
    have hpm : Unit.p ν m ≤ C * (2/κ)^a * frozen ν n h := by
      refine (hu m (min h n) hm₁ (le_min hmh hmn)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
          (by linarith only [ha])) hC₀.le) hF.le)
      have hle : ((min h n : ℕ):ℝ) ≤ n := Nat.cast_le.mpr (min_le_right _ _)
      rw [div_le_div_iff₀ (by linarith only [hm₃]) hκ]
      calc
        _ ≤ (n:ℝ) * κ := mul_le_mul_of_nonneg_right hle hκ.le
        _ ≤ 2 * m := by linarith only [hm₂,hm₃]
    calc
      _ ≤ G * prediction (temperature betaChi (Unit.T ν) n t) (centered μ d) m :=
        hnest _ μ hμ hm₁ hmh (centered_continuous μ d) (dependsOn_box_mono hm₁ (centered_depends μ d))
      _ ≤ G * (N * (C * (2/κ)^a * frozen ν n h)) := mul_le_mul_of_nonneg_left
        ((hbd n t ht μ hμ d m hm₁ hm).trans (mul_le_mul_of_nonneg_left hpm hN.le)) hG₀.le
      _ = N₁ * frozen ν n h := by unfold N₁; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hN,hN₂]) hF.le
  have hnm : n ≤ m₀ := by
    have : (n:ℝ) ≤ 1/κ := by rw [le_div_iff₀ hκ,mul_comm]; exact h₂.le
    exact Nat.cast_le.mp (this.trans hm₀)
  refine (prediction_two μ d _ hh).trans ?_
  have hle : Unit.p ν m₀ ≤ frozen ν n h := Unit.p_antitone hν ((min_le_right _ _).trans hnm)
  calc
    _ = N₂ * Unit.p ν m₀ := (div_mul_cancel₀ _ (hP _).ne').symm
    _ ≤ N₂ * frozen ν n h := mul_le_mul_of_nonneg_left hle hN₂.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hN,hN₁]) hF.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
