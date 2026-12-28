module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Separated

/-! The fourth moment in the local harmonic units on a magnetic interval.
All translates of the observation box use the same volume threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Critical (slidingConstant slidingConstant_pos)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube project)
open Four (price Fits)

variable {ν : State} {δ A : ℝ}

theorem fourth_cell (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hs : Four.Separated ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      ∀ o : Site, ∀ F : Finset Site, Fits F o j →
      ∀ᶠ L : Side in atTop, ∀ z : Cube L,
        Trail.expectation (rotor L hh.le) (Trail.duration F (fun x => z + project L x) ^ 4) ≤
          C * ((↑((2:ℕ)^j):ℝ)^3 * harmonic h)^4 := by
  obtain ⟨k,hk,ht⟩ := Four.contraction hν hδ hA hy
  obtain ⟨a,K,ha,hK,hq⟩ := hs k hk
  obtain ⟨e,B,he,hB,hv⟩ := neutral_of_separated hν hδ hA hy hs
  have hc := slidingConstant_pos
  have hp := lt_min ha he
  let D := Real.sqrt (max 1 B)
  have hD : 1 ≤ D := Real.one_le_sqrt.mpr (le_max_left ..)
  have hd := zero_lt_one.trans_le hD
  have hhK := Four.budget_pos hν k hK
  refine ⟨min a e / Real.sqrt slidingConstant,by positivity,fun b hb => ?_⟩
  obtain ⟨c,hc',hl⟩ := harmonic_lower hν hδ hA hy hb
  refine ⟨Four.budget ν k K * (D/c)^4,by positivity,fun j h hh hm hm' o F hf => ?_⟩
  have hi (i : ℕ) (hij : i ≤ j) := inner_level hν hp (one_le_pow₀ one_le_two)
    (Nat.pow_le_pow_right (by decide) hij) hm'
  have hprice (i : ℕ) (hij : i ≤ j) :
      Real.sqrt (Charge.axial (state h) (2^i)) ≤ price ν D i := by
    have hz := hv i h hh ((hi i hij).trans
      (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _)))
    rw [price,amplitude,show D = Real.sqrt (max 1 B) from rfl,← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (hz.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Charge.axial_nonneg hν _)))
  have hq' (r : ℕ) (hr : r+k ≤ j) :=
    hq r h hh ((hi _ hr).trans (mul_le_mul_of_nonneg_right
      (min_le_left ..) (Real.sqrt_nonneg _))) D hD (fun d hd => hprice d (hd.trans hr))
  have hscale : Four.scale ν D j ≤ D/c * ((↑((2:ℕ)^j):ℝ)^3 * harmonic h) := by
    rw [Four.scale,price,Nat.cast_pow,Nat.cast_two]
    have ht' : D * amplitude ν (2^j) ≤ D/c * harmonic h :=
      le_trans (le_of_eq (by field_simp))
        (mul_le_mul_of_nonneg_left (hl j h hh hm) (by positivity))
    exact (mul_le_mul_of_nonneg_left ht' (by positivity)).trans_eq (by ring)
  filter_upwards [Four.iterate hν hh hD hK hk (ht _ hd) hq' j le_rfl o F hf] with L hL z
  refine (hL z).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Four.scale_pos hν hd j).le hscale 4) hhK.le).trans_eq ?_)
  rw [mul_pow,mul_assoc]

theorem fourth_of_separated (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hs : Four.Separated ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ b : ℝ, 0 < b → ∃ C : ℝ, 0 < C ∧
      ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      ∀ᶠ L : Side in atTop, ∀ z : Cube L,
        Trail.expectation (rotor L hh.le)
          (Trail.duration (box (2^j)) (fun x => z + project L x) ^ 4) ≤
          C * ((↑((2:ℕ)^j):ℝ)^3 * harmonic h)^4 := by
  obtain ⟨a,ha,hg⟩ := fourth_cell hν hδ hA hy hs
  refine ⟨a,ha,fun b hb => ?_⟩
  obtain ⟨C,hC,hf⟩ := hg b hb
  refine ⟨C,hC,fun j h hh hm hm' => hf j h hh hm hm' (fun _ => -((2*2^j:ℕ):ℤ)) _ ?_⟩
  exact Finset.Subset.trans (Critical.Cut.box_subset (by omega : 2^j ≤ 2*2^j))
    (Four.fits_box j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
