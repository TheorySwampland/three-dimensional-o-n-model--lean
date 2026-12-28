module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Table.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four

/-! A separated four-point upper bound for double charges in the
physical field, and the resulting neutral-charge comparison. No
small-work condition is imposed on the field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Table (loss factor enlargement)
open StatisticalMechanics.PhaseDiagram.Decay.Growth (table_le_one)

variable {ν : State} {δ A : ℝ}

theorem separated (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    Four.Separated ν := by
  obtain ⟨c,hc,hc',hl⟩ := Table.inner_ordinary hν hδ hA hy
  obtain ⟨R,_,hr⟩ := Split.records hν hδ hA hy
  obtain ⟨L,C,hL,_,hb⟩ := Table.four_bound
  intro k _
  obtain ⟨n,hn,hn'⟩ := Table.choose_offset hc L k
  let S := factor (loss (n+k)/c) * enlargement R c (n+k)
  have hp := amplitude_pos hν (2^(n+k))
  let K := max (amplitude ν (2^(n+k)) ^ 4)⁻¹ (C * S^4)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left ..)
  refine ⟨1,K,zero_lt_one,hK,fun i h hh hm B hB hv o F hf a ha b hb' d hd e he hs => ?_⟩
  rw [one_mul] at hm
  rcases le_total i n with hi|hi
  · have ht : amplitude ν (2^(n+k)) ≤ Four.price ν B (i+k) := by
      refine (Real.sqrt_le_sqrt (Charge.axial_antitone hν
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hi k)))).trans ?_
      exact le_mul_of_one_le_left (amplitude_pos hν _).le hB
    refine (table_le_one (N := 2) (i := 0) (j := 1) (by decide) (state h) _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    rw [le_inv_mul_iff₀ (pow_pos hp 4),mul_one]
    exact pow_le_pow_left₀ hp.le ht 4
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hi
  let x := ![a,b,d,e]
  have hp' := Table.placed hν hh hc hc' hl hr hL hn hn' m hm hB hv hf x
    (Table.tuple_mem ha hb' hd he) (Table.tuple_distance hs)
  have ht := hb h hh _ _ _ _ _ _ hp'
  let u := boxDensity ν (2^(m+n+k))
  have hu : 0 < u := boxDensity_pos hν (by positivity)
  change Trail.fourCharge h a b d e ≤
    C * (factor (loss (n+k) * u / (c * u)) *
      (enlargement R c (n+k) * Four.price ν B (m+n+k)))^4 at ht
  rw [mul_div_mul_right _ _ hu.ne',← mul_assoc (factor ..),mul_pow,← mul_assoc C] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem neutral_bound (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ c * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j) :=
  neutral_of_separated hν hδ hA hy (separated hν hδ hA hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
