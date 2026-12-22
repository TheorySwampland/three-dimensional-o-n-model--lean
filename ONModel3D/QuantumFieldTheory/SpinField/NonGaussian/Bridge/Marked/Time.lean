module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Trial.Probe

/-! A time mark uses the terminal decrease of squared radius. For
a pristine set its first moment is the actual same-sign insertion
on the remaining graph, with the factor one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open MeasureTheory Filter
open scoped ENNReal

variable {I E : Type}

def stay (Y : Finset I) (r : I → ℝ) : ℝ := ∑ y ∈ Y, (1-r y)

def unitTime (Y : Finset I) (m : ℝ) (r : I → ℝ) := stay Y r / m

theorem measurable_unitTime (Y : Finset I) (m : ℝ) : Measurable (unitTime Y m) := by
  unfold unitTime stay
  fun_prop

variable [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {q : I → ℝ}

theorem one (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a b y : I) (hy : q y = 1) :
    (∫⁻ t, ENNReal.ofReal (vacuum g (t 0)) * ENNReal.ofReal (1-t 0 y)
        ∂Walk.paths g a b (initial q)) = ENNReal.ofReal (pairSource g q a b y / 2) := by
  rw [← Occupation.one_moment_at g h₀ a b y hy,← Occupation.identity_at g h₀ h₁]
  refine lintegral_congr_ae ?_
  filter_upwards [Walk.paths_bound g a b (h := initial q) h₀] with t ht
  rw [Occupation.one_mark g y ht.1,mul_comm (1-t 0 y),ENNReal.ofReal_mul (vacuum_pos _ _).le]

theorem first (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a b : I) {Y : Finset I}
    (hy : ∀ y ∈ Y, q y = 1) {m : ℝ} (hm : 0 < m) :
    (∑' w, read g q a b (fun r => ENNReal.ofReal (unitTime Y m r)) w) =
      ENNReal.ofReal ((∑ y ∈ Y, pairResponse g q a b y / 2) / m) := by
  rw [read_sum _ _ _ _ (measurable_unitTime Y m).ennreal_ofReal]
  let f := fun y (t : History I) => ENNReal.ofReal (vacuum g (t 0)) * ENNReal.ofReal (1-t 0 y)
  have hf (y) : Measurable (f y) :=
    (((continuous_vacuum g).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal).mul
      (show Measurable (fun t : History I => 1-t 0 y) by fun_prop).ennreal_ofReal
  have he : (∫⁻ t, cost g (fun r => ENNReal.ofReal (unitTime Y m r)) t
      ∂Walk.paths g a b (initial q)) =
      (∫⁻ t, ∑ y ∈ Y, f y t ∂Walk.paths g a b (initial q)) / ENNReal.ofReal m := by
    rw [div_eq_mul_inv,← lintegral_mul_const _
      (Finset.measurable_sum Y fun y _ => hf y)]
    refine lintegral_congr_ae ?_
    filter_upwards [Walk.paths_bound g a b (h := initial q) h₀] with t ht
    have hn (y) (_ : y ∈ Y) : 0 ≤ 1-t 0 y := sub_nonneg.mpr ((ht.2.trans h₁) y)
    rw [cost,unitTime,stay,ENNReal.ofReal_div_of_pos hm,ENNReal.ofReal_sum_of_nonneg hn,
      div_eq_mul_inv,← mul_assoc,Finset.mul_sum]
  have hn (y) (_ : y ∈ Y) : 0 ≤ pairSource g q a b y / 2 :=
    div_nonneg (pairSource_nonneg g h₀ _ _ _) zero_le_two
  rw [he,lintegral_finsetSum Y (fun y _ => hf y)]
  have he' (y) (h : y ∈ Y) : (∫⁻ t, f y t ∂Walk.paths g a b (initial q)) =
      ENNReal.ofReal (pairSource g q a b y / 2) := one g h₀ h₁ a b y (hy y h)
  rw [Finset.sum_congr rfl he',← ENNReal.ofReal_sum_of_nonneg hn,
    ← ENNReal.ofReal_div_of_pos hm,← ENNReal.ofReal_div_of_pos (vacuum_pos _ _)]
  simp only [pairResponse,Finset.sum_div,div_right_comm _ m (vacuum _ _),
    div_right_comm _ 2 (vacuum _ _)]

theorem row_first (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a : I) (T : Finset I) {Y : Finset I}
    (hy : ∀ y ∈ Y, q y = 1) {m : ℝ} (hm : 0 < m) :
    (∑ b ∈ T, ∑' w, read g q a b (fun r => ENNReal.ofReal (unitTime Y m r)) w) =
      ENNReal.ofReal (Trial.markMass g q a T Y / m) := by
  simp_rw [first g h₀ h₁ a _ hy hm]
  rw [Trial.markMass,Finset.sum_div]
  rw [ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => div_nonneg (Finset.sum_nonneg (fun y _ =>
    div_nonneg (pairResponse_nonneg g h₀ _ _ _) zero_le_two)) hm.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
