module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Band.Windows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Bound the common affine coefficients and extend the comparison to the large-curvature part of the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band

open Real Set

variable {a b C K s : ℝ} {n m j : ℕ} {f : ℝ → ℝ}

theorem finish (hK : 0 < K) (hC : 0 < C) (j : ℕ) :
    ∃ D > (0:ℝ), ∀ {m : ℕ}, j ≤ m → ∀ (f : ℝ → ℝ) (a b : ℝ),
      (∀ s ∈ Icc (small m) 1, |f s| ≤ K) →
      (∀ s ∈ Icc (small m) (base j), |f s-(a+b*s)| ≤ C*s^(7/4:ℝ)) →
      |a| ≤ D ∧ |b| ≤ D ∧ ∀ s ∈ Icc (small m) 1, |f s-(a+b*s)| ≤ D*s^(7/4:ℝ) := by
  let A := 4*(K+C)
  let B := A/base j
  let E := (K+A+B)/(base j)^(7/4:ℝ)
  have hj := base_pos j
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hE : 0 < E := by unfold E; positivity
  refine ⟨A+B+C+E,by positivity,?_⟩
  intro m hm f a b hf hc
  have lo : small m ≤ base j/2 := by
    rw [small,base,show (1/2:ℝ)^(80*j)/2 = (1/2:ℝ)^(80*j+1) by rw [pow_succ]; ring]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have maxval (s : ℝ) (hs : s ∈ Icc (base j / 2) (base j)) : |a+b*s| ≤ K+C := by
    have h₀ := lo.trans hs.1
    have h₁ := hs.2.trans (base_le j)
    have hi := (hc s ⟨h₀,hs.2⟩).trans (mul_le_of_le_one_right hC.le
      (rpow_le_one ((small_pos _).le.trans h₀) h₁ (by norm_num)))
    have hh := hf s ⟨h₀,h₁⟩
    rw [abs_le] at hh hi ⊢
    constructor <;> linarith only [hh.1,hh.2,hi.1,hi.2]
  have hu := abs_le.mp (maxval _ (right_mem_Icc.mpr (half_le_self hj.le)))
  have hl := abs_le.mp (maxval _ (left_mem_Icc.mpr (half_le_self hj.le)))
  have ha : |a| ≤ A := by
    rw [abs_le]
    unfold A
    constructor <;> linarith only [hl.1,hl.2,hu.1,hu.2,hK,hC]
  have hb : |b| ≤ B := by
    rw [show B = A/base j from rfl,le_div_iff₀ hj,← abs_of_pos hj,← abs_mul,abs_le]
    unfold A
    constructor <;> linarith only [hl.1,hl.2,hu.1,hu.2]
  refine ⟨by linarith only [ha,hB,hC,hE],by linarith only [hb,hA,hC,hE],?_⟩
  intro s hs
  have hp := (small_pos m).trans_le hs.1
  rcases le_total s (base j) with h|h
  · exact (hc s ⟨hs.1,h⟩).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hA,hB,hE]) (by positivity))
  have hx : |b*s| ≤ B := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans hb
  refine (abs_sub _ _).trans ((add_le_add (hf _ hs)
    ((abs_add_le ..).trans (add_le_add ha hx))).trans ?_)
  calc
    _ = E * (base j)^(7/4:ℝ) := by
      unfold E
      rw [div_mul_cancel₀ _ (rpow_pos_of_pos hj _).ne',add_assoc]
    _ ≤ _ := mul_le_mul (by linarith only [hA,hB,hC]) (rpow_le_rpow hj.le h (by norm_num))
      (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Band
end
