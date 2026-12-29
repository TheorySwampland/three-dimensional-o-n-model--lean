module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Cost

/-! A fixed interior reading that retains a power of the mesh forces
a subsequence with divergent weighted thermal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable Dipole)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


variable {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {A H : Dipole}


variable {ρ ρ' c : ℝ}

private theorem slack (hr : 0 < ρ) (hr' : ρ < ρ') :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ρ'*(1-δ) - ρ - 3*δ := by
  let d := (ρ'-ρ) / (2 * (ρ'+3))
  have hq : 0 < ρ' := hr.trans hr'
  have hd : 0 < d := div_pos (sub_pos.mpr hr') (by positivity)
  refine ⟨d,hd,(div_lt_one (by positivity)).mpr (by linarith only [hr,hq]),?_⟩
  have hp : d * (2 * (ρ'+3)) = ρ'-ρ := div_mul_cancel₀ _ (by positivity)
  linarith only [hp,hr']

private theorem power_test {n C d B : ℝ} (hn : 0 < n) (hc : 0 < c)
    (hC : 0 < C) (hd : 0 ≤ d) (hu : δ < 1)
    (hh : c * n^(-ρ) ≤ C * n^(3*δ) * d^(1-δ))
    (hi : C * ((4:ℝ)^ρ' * max 1 B)^(1-δ) / c < n^(ρ'*(1-δ)-ρ-3*δ)) :
    B ≤ (n/4)^ρ' * d := by
  by_contra! hb
  have hk : n^ρ' * d ≤ (4:ℝ)^ρ' * max 1 B := by
    have hm := mul_le_mul_of_nonneg_left (hb.le.trans (le_max_right 1 B))
      (show 0 ≤ (4:ℝ)^ρ' by positivity)
    rw [← mul_assoc,← Real.mul_rpow (by norm_num) (by positivity),
      mul_div_cancel₀ n (by norm_num : (4:ℝ) ≠ 0)] at hm
    exact hm
  have hm := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hn.le _) hd)
    hk (sub_nonneg.mpr hu.le)
  rw [Real.mul_rpow (by positivity) hd,← Real.rpow_mul hn.le] at hm
  apply not_lt_of_ge _ hi
  rw [le_div_iff₀ hc,mul_comm _ c]
  have ht := mul_le_mul_of_nonneg_right hh
    (Real.rpow_nonneg hn.le (ρ'*(1-δ)-3*δ))
  rw [mul_assoc c,← Real.rpow_add hn,show -ρ + (ρ'*(1-δ)-3*δ) = ρ'*(1-δ)-ρ-3*δ by ring] at ht
  refine ht.trans ?_
  rw [mul_right_comm _ (d^_),mul_assoc C,← Real.rpow_add hn,add_sub_cancel]
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left hm hC.le

theorem witness (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q)
    (A : Dipole) {X : Observable}
    (hX : ∀ δ : ℝ, 0 < δ → δ < 1 → loss hS h X A δ)
    (hc : 0 < c) (hr : 0 < ρ) (hr' : ρ < ρ')
    (hm : ∃ᶠ i in atTop,
      let Y := Infrared.sample hS (probeUnit ν S f) (reciprocal (u i) (h.pos i)) A
      c * (u i:ℝ)^(-ρ) ≤ mixedCov ν X Y) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun i => width 1 (u (k i)) ^ ρ' * D ν (width 1 (u (k i)))) atTop atTop := by
  obtain ⟨δ,hd,hu,ht⟩ := slack hr hr'
  obtain ⟨C,hC,hh⟩ := volume_cost hν hS hf h A hd hu (hX δ hd hu)
  obtain ⟨k,hk,hk'⟩ := extraction_of_frequently_atTop (hm.and_eventually hh)
  refine ⟨k,hk,tendsto_atTop.mpr fun B => ?_⟩
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (h.strict.comp hk).tendsto_atTop
  filter_upwards [((tendsto_rpow_atTop ht).comp hn).eventually_gt_atTop
    (C * ((4:ℝ)^ρ' * max 1 B)^(1-δ) / c)] with i hi
  simpa only [width,one_mul] using power_test (Nat.cast_pos.mpr (h.pos (k i))) hc hC
    (show 0 ≤ D ν (width 1 (u (k i))) from norm_nonneg _) hu
    ((hk' i).1.trans (hk' i).2) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
