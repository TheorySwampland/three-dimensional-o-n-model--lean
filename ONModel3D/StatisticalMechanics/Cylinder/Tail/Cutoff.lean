module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! For each desired power of the distance D, exposing order log D
boxes suffices. This number fits both the periodic coordinate chart and
the smallest permitted total field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open Filter Real

private theorem log_fourth (B : ℝ) :
    ∀ᶠ d : ℕ in atTop, 1 ≤ d ∧ 1 ≤ log d ∧ B * (log d)^4 ≤ d := by
  have ht := ((isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).const_mul_left B)
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (ht.bound one_pos)] with d hd hh he
  refine ⟨hd,hh,?_⟩
  rw [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)),one_mul] at he
  exact (le_abs_self _).trans he

private theorem fits {P r m d L : ℕ} (hd : d ≤ P * L)
    (h : 32*(P+1)*r*m^4 ≤ d) : 2*r*m^4 ≤ min d (L/16) := by
  have h₁ : 32*(r*m^4) ≤ 32*(P+1)*r*m^4 := by
    rw [mul_assoc (32*(P+1)),mul_assoc]
    exact Nat.mul_le_mul_left 32 (Nat.le_mul_of_pos_left _ (Nat.succ_pos P))
  have h₂ : (P+1) * (16 * (2*r*m^4)) ≤ (P+1) * L := by
    rw [show (P+1) * (16 * (2*r*m^4)) = 32*(P+1)*r*m^4 by ring]
    exact h.trans (hd.trans (Nat.mul_le_mul_right L (Nat.le_succ _)))
  have hh := Nat.le_of_mul_le_mul_left h₂ (Nat.succ_pos P)
  rw [mul_assoc 2 r] at hh ⊢
  omega

theorem cutoff (P r q : ℕ) {c B w : ℝ} (hc : 0 < c) (hB : 0 < B) (hw : 0 < w) :
    ∃ C > (0:ℝ), ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ {d L : ℕ}, d₀ ≤ d → P ≤ L → d ≤ P * L →
        ∃ m : ℕ, 1 ≤ m ∧ 2*r*m^4 ≤ min d (L/16) ∧
          ∀ k : ℕ, k ≤ m → m < 2*k →
            (q:ℝ)*log d ≤ c*k ∧ (q:ℝ)*log d + B*k ≤ w*(C*log L) := by
  let A := (2*q+1:ℝ)/c
  have hA : 0 < A := by unfold A; positivity
  let Z := (q:ℝ) + B*(A+1)
  have hZ : 0 < Z := by unfold Z; positivity
  obtain ⟨d₀,h₀⟩ := eventually_atTop.1
    (log_fourth (((32*(P+1)*r:ℕ):ℝ)*(A+1)^4))
  refine ⟨2*Z/w,by positivity,d₀,(h₀ d₀ le_rfl).1,?_⟩
  intro d L hd hP hL
  obtain ⟨hd',hg,hf⟩ := h₀ d hd
  let m := ⌈A*log d⌉₊
  have hp := zero_lt_one.trans_le hg
  have hm : 1 ≤ m := Nat.ceil_pos.mpr (mul_pos hA hp)
  have hm' : (m:ℝ) ≤ (A+1) * log d := by
    refine (Nat.ceil_lt_add_one (mul_pos hA hp).le).le.trans ?_
    rw [add_mul,one_mul]
    exact add_le_add le_rfl hg
  have ht : 32*(P+1)*r*m^4 ≤ d := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm' 4)
      (Nat.cast_nonneg (32*(P+1)*r) : (0:ℝ) ≤ _)
    rw [mul_pow,← mul_assoc] at hh
    exact_mod_cast hh.trans hf
  refine ⟨m,hm,fits hL ht,fun k hk hk' => ?_⟩
  have hl : log d ≤ 2 * log L := by
    rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow]
    exact log_le_log (Nat.cast_pos.mpr hd') (by
      exact_mod_cast hL.trans (by rw [sq]; exact Nat.mul_le_mul_right L hP))
  constructor
  · have ha : (2*q+1:ℝ)*log d ≤ c*(2*k) := by
      have hu : A*log d ≤ (2:ℝ)*k :=
        (Nat.le_ceil _).trans (by exact_mod_cast hk'.le)
      rwa [show (2*q+1:ℝ) = c*A by unfold A; field_simp, mul_assoc,
        mul_le_mul_iff_right₀ hc]
    linarith only [ha,hp]
  · calc
      _ ≤ (q:ℝ)*log d + B*((A+1)*log d) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hk).trans hm') hB.le)
      _ = Z * log d := by unfold Z; ring
      _ ≤ Z * (2 * log L) := mul_le_mul_of_nonneg_left hl hZ.le
      _ = _ := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
