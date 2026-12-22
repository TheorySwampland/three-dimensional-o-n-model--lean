module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! Fixed multiples of the outer radius in growth/outer.md and
growth/stop.md (1). The lower comparison may depend on the multiple.
The upper decay estimate uses one constant for all integer multiples. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone

open Filter MeasureTheory
open ArmLoss (Good)
open Budget (dyadicLog IsRecord)
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {δ t : ℝ}

theorem axial_multiple_lower (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, Good (dyadicLog (boxSum ν)) δ j →
      c * axial ν (2^j) ≤ axial ν (L * 2^j) := by
  obtain ⟨a,ha,h⟩ := axial_lower_good hν hδ L
  have hC := pointDecayConstant_pos
  refine ⟨a / pointDecayConstant,by positivity,?_⟩
  intro j hj
  refine le_trans ?_ (h j hj)
  have hu := axial_upper hν (by positivity : 0 < 2^j)
  rw [mul_div_assoc] at hu
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ a / pointDecayConstant)).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']
  rfl

/-- The choice of C precedes that of the integer multiple L. -/
theorem axial_multiple_decay (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Good (dyadicLog (boxSum ν)) δ j →
      ∀ L : ℕ, 0 < L → axial ν (L * 2^j) ≤ C * axial ν (2^j) / L := by
  obtain ⟨a,ha,h⟩ := axial_lower_good_one hν hδ
  have hC := pointDecayConstant_pos
  have hS := slidingConstant_pos
  let C := pointDecayConstant * slidingConstant / a
  have hCp : 0 < C := by unfold C; positivity
  refine ⟨C,hCp,?_⟩
  intro j hj L hL
  refine (axial_multiple_upper hν (by positivity) hL).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = C * (a * boxDensity ν (2^j)) := by
      rw [← mul_assoc]
      unfold C
      rw [div_mul_cancel₀ _ ha.ne']
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (h j hj) hCp.le

/-- In the first-crossing estimate the transverse multiple can be
chosen after the endpoint separation D and before the record radius. -/
theorem axial_outer_error (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ)
    (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ j : ℕ, Good (dyadicLog (boxSum ν)) δ j →
      axial ν (L * 2^j) ≤ ε * axial ν (D * 2^j) := by
  obtain ⟨c,hc,hl⟩ := axial_multiple_lower hν hδ D
  obtain ⟨C,_,hu⟩ := axial_multiple_decay hν hδ
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C / (ε * c))] with L hL he
  intro j hj
  have hh : C / L ≤ ε * c := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp he
  refine (hu j hj L hL).trans ?_
  rw [← div_mul_eq_mul_div]
  refine (mul_le_mul_of_nonneg_right hh (axial_nonneg hν _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl j hj) hε.le

/-- Every radius lying in a fixed annulus about a good dyadic radius
has a comparable axial correlation. No jump at the new radius is used. -/
theorem axial_annulus (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ)
    (L M : ℕ) (hM : 0 < M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ, Good (dyadicLog (boxSum ν)) δ j →
      ∀ r : ℕ, 2^j ≤ M*r → r ≤ L * 2^j →
        c * axial ν (2^j) ≤ axial ν r ∧ axial ν r ≤ C * axial ν (2^j) := by
  obtain ⟨c,hc,hl⟩ := axial_multiple_lower hν hδ L
  obtain ⟨a,ha,hu⟩ := axial_lower_good_one hν hδ
  have hC := pointDecayConstant_pos
  let C := pointDecayConstant * (M : ℝ)^3 / a
  have hCp : 0 < C := by unfold C; positivity
  refine ⟨c,C,hc,hCp,?_⟩
  intro j hj r hr hr'
  refine ⟨(hl j hj).trans (axial_antitone hν hr'),?_⟩
  have hx : (↑(2^j : ℕ) : ℝ) ≤ M * ‖(Pi.single 0 (r : ℤ) : Site)‖ := by
    rw [Pi.norm_single,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hr
  refine (twoPoint_le_density hν (by positivity) hM hx).trans ?_
  calc
    _ = C * (a * boxDensity ν (2^j)) := by rw [← mul_assoc]; unfold C; rw [div_mul_cancel₀ _ ha.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu j hj) hCp.le

private theorem round_bounds (ht : 0 < t) :
    ∃ L M : ℕ, 0 < M ∧ ∀ᶠ j : ℕ in atTop,
      2^j ≤ M * ⌊t * (2 : ℝ)^j⌋₊ ∧ ⌈t * (2 : ℝ)^j⌉₊ ≤ L * 2^j := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2 / t)
  have hMp := (lt_trans (by positivity : (0 : ℝ) < 2 / t) hM)
  refine ⟨⌈t⌉₊,M,Nat.cast_pos.mp hMp,?_⟩
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [(hpow.const_mul_atTop ht).eventually_ge_atTop 2] with j hj
  constructor
  · have hh : t * (2 : ℝ)^j ≤ 2 * ⌊t * (2 : ℝ)^j⌋₊ := by
      linarith only [hj,Nat.lt_floor_add_one (t * (2 : ℝ)^j)]
    have hr : (2 : ℝ)^j ≤ M * (⌊t * (2 : ℝ)^j⌋₊ : ℝ) := by
      linarith only [mul_le_mul_of_nonneg_left hh hMp.le,
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ ht).mp hM).le
          (by positivity : 0 ≤ (2 : ℝ)^j)]
    exact_mod_cast hr
  · rw [Nat.ceil_le,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil t) (by positivity)

/-- A common pair of constants for either rounding of the real multiple. -/
theorem axial_round (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      Good (dyadicLog (boxSum ν)) δ j →
        c * axial ν (2^j) ≤ axial ν ⌊t * (2 : ℝ)^j⌋₊ ∧
        axial ν ⌊t * (2 : ℝ)^j⌋₊ ≤ C * axial ν (2^j) ∧
        c * axial ν (2^j) ≤ axial ν ⌈t * (2 : ℝ)^j⌉₊ ∧
        axial ν ⌈t * (2 : ℝ)^j⌉₊ ≤ C * axial ν (2^j) := by
  obtain ⟨L,M,hM,hR⟩ := round_bounds ht
  obtain ⟨c,C,hc,hC,h⟩ := axial_annulus hν hδ L M hM
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hR] with j hj
  intro hg
  have hm := Nat.floor_le_ceil (t * (2 : ℝ)^j)
  obtain ⟨hl,hu⟩ := h j hg _ hj.1 (hm.trans hj.2)
  exact ⟨hl,hu,h j hg _ (hj.1.trans (Nat.mul_le_mul_left M hm)) hj.2⟩

theorem axial_round_record (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      IsRecord (dyadicLog (boxSum ν)) δ j →
        c * axial ν (2^j) ≤ axial ν ⌊t * (2 : ℝ)^j⌋₊ ∧
        axial ν ⌊t * (2 : ℝ)^j⌋₊ ≤ C * axial ν (2^j) ∧
        c * axial ν (2^j) ≤ axial ν ⌈t * (2 : ℝ)^j⌉₊ ∧
        axial ν ⌈t * (2 : ℝ)^j⌉₊ ≤ C * axial ν (2^j) := by
  obtain ⟨c,C,hc,hC,h⟩ := axial_round hν hδ ht
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with j hj hj'
  exact fun hr => hj (ArmLoss.good_of_record hr hj' le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Cone
