module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A normalized maximum of the free prediction of one observable in one
row. It is far from the support if the power comparison fails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Shell
open Critical MeasureTheory

variable {β p : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem prediction_smul (a : ℝ) (X : Observable) (n : ℕ) :
    prediction β (a • X) n = |a| * prediction β X n := by
  have he σ : gibbsAverage β (box (n-1)) (a • X) σ = a * gibbsAverage β (box (n-1)) X σ :=
    integral_const_mul _ _
  simp only [prediction,he,abs_mul,integral_const_mul]

/-- The two bounds use the same support radius and the same endpoint. -/
structure Peak (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : ℝ)
    (K n r : ℕ) (X : Observable) : Prop where
  continuous : Continuous X
  support : DependsOn X (box r : Set Site)
  pos : 0 < r
  large : K * r ≤ n
  unit : prediction β X n = 1
  envelope : ∀ h, r ≤ h → h ≤ n → (h : ℝ) ^ p * prediction β X h ≤ (n : ℝ) ^ p
  small : ∀ h, 2 * r ≤ h → h ≤ n → K * ((h : ℝ) ^ p * mirror ν X h) ≤ (n : ℝ) ^ p

theorem peak (hp : 0 ≤ p) {D : ℝ} {K r L : ℕ} (hK : 0 < K) (hr : 0 < r)
    (hL : 2 * r ≤ L) {X : Observable} (hX : Continuous X) (hs : DependsOn X (box r : Set Site))
    (hd : ∀ t, r ≤ t → prediction β X t ≤ D * prediction β X r) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ h : ℕ, 2 * r ≤ h → h ≤ L → (h : ℝ) ^ p * mirror ν X h ≤ A)
    (hlt : max (D * (K : ℝ) ^ p) K * ((r : ℝ) ^ p * prediction β X r + A) <
      (L : ℝ) ^ p * prediction β X L) :
    ∃ n Y, Peak β ν p K n r Y := by
  let C := max (D * (K : ℝ) ^ p) (K : ℝ)
  have hC : 0 < C := lt_of_lt_of_le (Nat.cast_pos.mpr hK) (le_max_right _ _)
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image (Finset.Icc r L)
    (fun t : ℕ => (t : ℝ) ^ p * prediction β X t) ⟨L,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩⟩
  obtain ⟨hrn,hnL⟩ := Finset.mem_Icc.mp hn
  have hb := hlt.trans_le (hm L (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have hz := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg r) p) (prediction_nonneg (β := β) X r)
  have hnum : 0 < prediction β X n := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hC.le (add_nonneg hz hA)) hb)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hlarge : K * r ≤ n := by
    by_contra! hnr
    have hpw := Real.rpow_le_rpow (Nat.cast_nonneg n)
      (show (n : ℝ) ≤ K * (r : ℝ) by exact_mod_cast hnr.le) hp
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hpw
    apply hb.not_ge
    calc
      _ ≤ (K : ℝ) ^ p * (r : ℝ) ^ p * (D * prediction β X r) :=
        mul_le_mul hpw (hd n hrn) hnum.le (by positivity)
      _ = D * (K : ℝ) ^ p * ((r : ℝ) ^ p * prediction β X r) := by ring
      _ ≤ C * ((r : ℝ) ^ p * prediction β X r + A) :=
        mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right hA) hz hC.le
  let a := (prediction β X n)⁻¹
  have ha : |a| = a := abs_of_pos (inv_pos.mpr hnum)
  refine ⟨n,a • X,hX.const_smul a,fun σ τ he => congrArg (a * ·) (hs he),hr,hlarge,?_,?_,?_⟩
  · rw [prediction_smul,ha,inv_mul_cancel₀ hnum.ne']
  · intro t hrt htn
    rw [prediction_smul,ha,← div_eq_inv_mul,← mul_div_assoc,div_le_iff₀ hnum]
    exact hm t (Finset.mem_Icc.mpr ⟨hrt,htn.trans hnL⟩)
  · intro t hrt htn
    rw [mirror_smul,ha,← div_eq_inv_mul,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hnum]
    exact (mul_le_mul_of_nonneg_left (ht t hrt (htn.trans hnL)) (Nat.cast_nonneg K)).trans
      ((mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left hz) hA hC.le).trans hb.le)

/-- At a fixed integer ratio below the maximum the prediction is bounded
and the mirror norm is small. -/
theorem Peak.slice {K n r k : ℕ} {X : Observable} (h : Peak β ν p K n r X) (hp : 0 ≤ p)
    (hk : 0 < k) (hK : 2 * k ≤ K) :
    prediction β X (n / k) ≤ (2 * k : ℝ) ^ p ∧ K * mirror ν X (n / k) ≤ (2 * k : ℝ) ^ p := by
  have hlow : 2 * r ≤ n / k := by
    refine (Nat.le_div_iff_mul_le hk).mpr ?_
    calc
      2 * r * k = 2 * k * r := by ring
      _ ≤ K * r := Nat.mul_le_mul_right r hK
      _ ≤ n := h.large
  have hr := h.pos
  have ht : 0 < n / k := by omega
  have hh : (n : ℝ) ≤ 2 * k * (n / k : ℕ) := by
    have he : n < k * (n / k + 1) := by
      have := Nat.lt_mul_div_succ n hk
      simpa only [Nat.succ_eq_add_one] using this
    have hq : n ≤ 2 * k * (n / k) := by
      refine he.le.trans ?_
      calc
        k * (n / k + 1) ≤ k * (n / k + n / k) := Nat.mul_le_mul_left k (by omega)
        _ = 2 * k * (n / k) := by ring
    exact_mod_cast hq
  have hh' := Real.rpow_le_rpow (Nat.cast_nonneg _) hh hp
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),mul_comm] at hh'
  have ha := Real.rpow_pos_of_pos (show 0 < ((n / k : ℕ) : ℝ) from Nat.cast_pos.mpr ht) p
  have hn : n / k ≤ n := Nat.div_le_self _ _
  constructor
  · exact le_of_mul_le_mul_left ((h.envelope _ (by omega) hn).trans hh') ha
  · have hs := h.small _ hlow hn
    rw [mul_left_comm] at hs
    exact le_of_mul_le_mul_left (hs.trans hh') ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
