module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Ring
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! The same-radius comparison Y ≤ C R³ b² is equivalent to a
positive relative lower power for the second-harmonic mass. In one
direction it suffices to assume the comparison on a dyadic tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : State} {δ A : ℝ}

theorem charge_all (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (hA : 1 ≤ A)
    (h : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (R : ℕ) :
    Charge.Regular (Charge.mass ν) δ (1001*A) R := by
  intro r hr hrR
  let j := Nat.log 2 R + 1
  have hR : 1 ≤ R := hr.trans hrR
  have hl : R ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
  have hu : 2^j ≤ 2*R := by
    unfold j
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have ht := (Charge.mass_mono hν hu).trans (Charge.mass_doubling hν R)
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have he := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hp (Nat.cast_le.mpr hl)) hδ.le
  refine (h j r hr (hrR.trans hl)).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (zero_le_one.trans hA)) ht
    (Charge.mass_pos hν _).le (mul_nonneg (zero_le_one.trans hA) (by positivity))).trans_eq
      (by ring)

theorem charge_criterion (hν : IsFreeBoundaryState betaChi ν) :
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop, a * Charge.mass ν (2^j) ≤
      ((2 : ℝ)^j)^3 * Charge.axial ν (2^j)) ↔
    (∃ δ A : ℝ, 0 < δ ∧ 1 ≤ A ∧ ∀ R : ℕ, Charge.Regular (Charge.mass ν) δ A R) := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨δ,A,hδ,hA,he⟩ := charge_records hν ha h
    exact ⟨δ,1001*A,hδ,by linarith only [hA],charge_all hν hδ hA he⟩
  · rintro ⟨δ,A,hδ,hA,h⟩
    obtain ⟨L,c,_,hc,hc'⟩ := Charge.kernel_lower_regular hν hδ hA 1
    have ht : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    refine ⟨c/27,by positivity,?_⟩
    filter_upwards [ht.eventually_ge_atTop L] with j hj
    let R := (2 : ℕ)^j
    have hr : 1 ≤ R := one_le_pow₀ one_le_two
    have ha : c * (Charge.mass ν R / (box R).card) ≤ Charge.axial ν R := by
      refine hc' R hj (h R) (Pi.single 0 (R : ℤ)) ?_
      rw [one_mul,box_mem_iff]
      intro i
      by_cases hi : i = 0
      · simp [hi]
      · simp [Pi.single_eq_of_ne hi]
    have hv : ((box R).card : ℝ) ≤ 27 * ((2 : ℝ)^j)^3 := by
      have hh := StatisticalMechanics.Stiffness.Compact.box_card_le 1 hr
      norm_num [R] at hh
      exact hh
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (Charge.Cube.card_pos R))] at ha
    have he := ha.trans (mul_le_mul_of_nonneg_left hv (Charge.axial_nonneg hν R))
    change c/27 * Charge.mass ν R ≤ ((2 : ℝ)^j)^3 * Charge.axial ν R
    linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
