module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Harmonic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Comparison

/-! A translated subcube of the annulus from r to 16r sees at least
the charge-two axial value at 16r. A positive fraction of axial mass
therefore gives a fixed gain in four dyadic steps and a uniform
power on every interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian Budget
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)

variable {ν : State} {a : ℝ}

theorem charge_shell (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ)^3 * Charge.axial ν (16*r) ≤ Charge.mass ν (16*r) - Charge.mass ν r := by
  have hs : Charge.Cube.right r ⊆ box (16*r) \ box r := by
    intro x hx
    have ht := (Charge.Cube.coord_right hx).1
    refine Finset.mem_sdiff.mpr ⟨Charge.Cube.subset_right (by omega) hx,fun h => ?_⟩
    have hh := (box_mem_iff _ _).mp h 0
    omega
  have h₀ : (r : ℝ)^3 ≤ (Charge.Cube.right r).card := by
    rw [Charge.Cube.card_right,box_card]
    exact_mod_cast Nat.pow_le_pow_left (by omega : r ≤ 2*r+1) 3
  have he := Finset.sum_sdiff (f := Charge.kernel ν)
    (Critical.Cut.box_subset (show r ≤ 16*r by omega))
  rw [Charge.mass,Charge.mass,← he,add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_right h₀ (Charge.axial_nonneg hν _)).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Charge.kernel_nonneg hν _))
  refine Finset.sum_le_sum fun x hx => Charge.kernel_axis_le hν ?_
  exact (Charge.Cube.l1_le (Charge.Cube.subset_right (le_refl (5*r)) hx)).trans (by omega)

/-- A charge gain on each late four-step window, with no assumption
on the preceding history. -/
theorem charge_gain (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a)
    (h : ∀ᶠ j : ℕ in atTop, a * Charge.mass ν (2^j) ≤
      ((2 : ℝ)^j)^3 * Charge.axial ν (2^j)) :
    ∀ᶠ i : ℕ in atTop, (1+a/4096) * Charge.mass ν (2^i) ≤ Charge.mass ν (2^(i+4)) := by
  filter_upwards [(tendsto_add_atTop_nat 4).eventually h] with i hi
  have hm := Charge.mass_mono hν (show 2^i ≤ 2^(i+4) from
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right i 4))
  have hs := charge_shell hν (show 1 ≤ (2:ℕ)^i from one_le_pow₀ one_le_two)
  rw [show (16 : ℕ)*2^i = 2^(i+4) by ring, Nat.cast_pow, Nat.cast_two] at hs
  change a * Charge.mass ν (2^(i+4)) ≤ ((2:ℝ)^(i+4))^3 * Charge.axial ν (2^(i+4)) at hi
  rw [pow_add (2:ℝ)] at hi
  linarith only [hi,hs,mul_le_mul_of_nonneg_left hm ha.le]

theorem charge_records (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a)
    (h : ∀ᶠ j : ℕ in atTop, a * Charge.mass ν (2^j) ≤
      ((2 : ℝ)^j)^3 * Charge.axial ν (2^j)) :
    ∃ δ A : ℝ, 0 < δ ∧ 1 ≤ A ∧ ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j) := by
  let δ := Real.logb 2 (1+a/4096) / 4
  have ht : 1 < 1+a/4096 := lt_add_of_pos_right _ (by positivity)
  have hδ : 0 < δ := div_pos (Real.logb_pos one_lt_two ht) (by norm_num)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_gain hν ha h)
  let x := dyadicLog (Charge.mass ν)
  have hg (i : ℕ) (hi : m ≤ i) : 4*δ + x i ≤ x (i+4) := by
    have hh := Real.logb_le_logb_of_le one_lt_two
      (mul_pos (zero_lt_one.trans ht) (Charge.mass_pos hν _)) (hm i hi)
    rw [Real.logb_mul (zero_lt_one.trans ht).ne' (Charge.mass_pos hν _).ne'] at hh
    unfold δ x dyadicLog
    linarith only [hh]
  let D := δ * (m+4)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨δ,(2:ℝ)^(D+δ),hδ,Real.one_le_rpow one_le_two (by positivity),fun j => ?_⟩
  apply Qualification.regular_of_log (Charge.mass_pos hν) (Charge.mass_mono hν) hδ.le
  change ∀ i ≤ j, x i - x j ≤ D - δ * ((j:ℝ)-i)
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hi
    by_cases he : max m i + 4 ≤ j
    · have hu := ih (j-4) (by omega) i (by omega)
      have hv := hg (j-4) (by omega)
      rw [Nat.sub_add_cancel (by omega : 4 ≤ j)] at hv
      rw [Nat.cast_sub (by omega : 4 ≤ j),Nat.cast_ofNat] at hu
      linarith only [hu,hv]
    · have hs : (j:ℝ)-i ≤ m+4 := by
        rw [← Nat.cast_sub hi]
        exact_mod_cast (show j-i ≤ m+4 by omega)
      have hx : x i ≤ x j := dyadicLog_mono (Charge.mass_pos hν) (Charge.mass_mono hν) hi
      exact (sub_nonpos.mpr hx).trans (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hs hδ.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
