module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Definition
import Mathlib.Tactic.Linarith

/-! The final radius choice for the nested boxes and selection of one center. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open StatisticalMechanics
open Equator.Window.Ramp.Budget

theorem choice {δ K : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℕ → ℝ), Trial.Spatial.Scale s δ K → ∀ (r R : ℕ),
      1 ≤ r → r ≤ R → (2 ≤ C * (s R / s r)) ∨
      ∃ n : ℕ, 2*r ≤ n ∧ 3*(256^j*n) ≤ R ∧ s n / s r ≤ C*(s R / s r) := by
  let d := 3 * 256^j
  have hd : 0 < d := by unfold d; positivity
  have hk : 0 < K := zero_lt_one.trans_le hK
  let C := 2*K*(2*(d:ℝ))^δ
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro s hs r R hr hR
  have hu := hs.positive R (hr.trans hR)
  have hl := hs.positive r hr
  have hstep (m : ℕ) (hm : 1 ≤ m) (hmR : m ≤ R) (h : R ≤ 2*d*m) :
      2*s m ≤ max 1 C * s R := by
    have hdiv : (R:ℝ)/m ≤ 2*(d:ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)
    have hbound := (hs.ratio m R hm hmR).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv hδ.le) hk.le
    have he : 2 * (s m / s R) ≤ max 1 C :=
      (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 2)).trans
        (by rw [← mul_assoc]; exact le_max_right _ _)
    rw [← mul_div_assoc] at he
    exact (div_le_iff₀ hu).mp he
  let n := R / d
  have hsml : d*n ≤ R := Nat.mul_div_le _ _
  have hbig : R < d*(n+1) := (Nat.div_lt_iff_lt_mul hd).mp
    (Nat.lt_succ_self n) |>.trans_eq (Nat.mul_comm _ _)
  by_cases h : 2*r ≤ n
  · have hn : 1 ≤ n := by omega
    have hnR : n ≤ R := (Nat.le_mul_of_pos_left n hd).trans hsml
    have hnr : R ≤ 2*d*n := by
      rw [mul_comm 2 d, mul_assoc]
      exact hbig.le.trans (Nat.mul_le_mul_left _ (by omega))
    refine Or.inr ⟨n,h,by rw [← mul_assoc]; exact hsml,?_⟩
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (le_trans (show s n ≤ 2*s n by linarith only [hs.positive n hn]) (hstep n hn hnR hnr)) hl.le
  · have hrr : R ≤ 2*d*r := by
      rw [mul_comm 2 d, mul_assoc]
      exact hbig.le.trans (Nat.mul_le_mul_left _ (by omega))
    left
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hl).mpr (hstep r hr hR hrr)

theorem cheap {n : ℕ} {f : ↥(box n) → ℝ} {B : ℝ}
    (h : (∑ i, f i) ≤ ((box n).card:ℝ)*B) : ∃ i, f i ≤ B := by
  by_contra! hh
  obtain ⟨i,hi⟩ : (box n).Nonempty := ⟨0,Critical.mem_box_norm.mpr (by simp)⟩
  have he : (∑ _i : ↥(box n), B) < ∑ i, f i :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨i,hi⟩,Finset.mem_univ _⟩ (fun i _ => hh i)
  exact not_le_of_gt he (by simpa using h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
