module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Absorb

/-! The fourth time moment is needed only at a maximum of the ratio
between the true neutral charges with and without field. There is no
restriction on the field work in this comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open Critical (slidingConstant slidingConstant_pos)
open Scaling.Record.Axis (density_upper)

variable {ν : State} {δ A a K : ℝ}

def Trail.Peak (ν : State) (h : ℝ) (j : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ j →
    Charge.axial (state h) (2^i) / Charge.axial ν (2^i) ≤
      Charge.axial (state h) (2^j) / Charge.axial ν (2^j)

theorem neutral_of_trail (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (ha : 0 < a) (hK : 0 < K)
    (ht : ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) → Trail.Peak ν h j →
      Trail.Fourth hh (box (2*2^j)) (K * Trail.clock (2^j) h ^ 4)) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ c * Real.sqrt (boxDensity ν (2^j)) →
      Charge.axial (state h) (2^j) ≤ B * Charge.axial ν (2^j) := by
  obtain ⟨e,B,he,hB,hb⟩ := Trail.absorb hν hδ hA hy hK
  have hc := slidingConstant_pos
  have hp := lt_min ha he
  refine ⟨min a e / Real.sqrt slidingConstant,B,by positivity,hB,fun j h hh hm => ?_⟩
  let f := fun i : ℕ => Charge.axial (state h) (2^i) / Charge.axial ν (2^i)
  obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image (Finset.range (j+1)) f
    ⟨j,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩
  have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hz : Trail.Peak ν h l := fun i hi =>
    hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hl')))
  have hd : 2^l ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hl'
  have hr : 1 ≤ (2:ℕ)^l := one_le_pow₀ one_le_two
  have hv := boxDensity_pos hν hr
  have hs : 0 < (↑((2:ℕ)^j):ℝ) := Nat.cast_pos.mpr (hr.trans hd)
  have hu : boxDensity ν (2^j) ≤ slidingConstant * boxDensity ν (2^l) := by
    refine (density_upper hν hr hd).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc.le ((div_le_one hs).mpr (Nat.cast_le.mpr hd))) hv.le
  have hm' : magnet h ≤ min a e * Real.sqrt (boxDensity ν (2^l)) := by
    refine hm.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by positivity)).trans_eq ?_)
    rw [Real.sqrt_mul hc.le,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hc).ne']
  have ht' := ht l h hh (hm'.trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _))) hz
  have hk := hb l h hh (hm'.trans
    (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _))) ht'
  have hn (n : ℕ) : 0 < Charge.axial ν (2^n) := kernel_pos hν _
  exact (div_le_iff₀ (hn j)).mp ((hmax j (Finset.mem_range.mpr (Nat.lt_succ_self _))).trans
    ((div_le_iff₀ (hn l)).mpr hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
