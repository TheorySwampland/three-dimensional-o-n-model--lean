module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Scale

/-! A dyadic cover of the positive depths and the cell side in each layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Filter Terminal Finset

variable {A ε : ℝ} {R r g W w : ℕ}

def levels (g W : ℕ) : ℕ := Nat.log 2 W - Nat.log 2 g + 1

def depth (g W : ℕ) (l : Fin (levels g W)) : ℕ := 2 ^ (Nat.log 2 g + l.val)

def ideal (ε : ℝ) (R w : ℕ) : ℝ := (w:ℝ) * ((R:ℝ)/w)^(-ε)

def side (ε : ℝ) (R w : ℕ) : ℕ := dyadic (ideal ε R w)

theorem Scales.depth_mem (h : Scales A R r g W) (l : Fin (levels g W)) :
    g ≤ depth g W l ∧ depth g W l ≤ W := by
  have hl := l.isLt
  unfold levels at hl
  have hm := Nat.log_mono_right (b := 2) h.le
  exact ⟨h.first_eq.symm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.log 2 g + l.val ≤ Nat.log 2 W by omega)).trans_eq h.last_eq⟩

theorem depth_apart (l l' : Fin (levels g W)) (h : l ≠ l') :
    2 * depth g W l ≤ depth g W l' ∨ 2 * depth g W l' ≤ depth g W l := by
  simp only [depth, ← pow_succ']
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
  · exact .inl (Nat.pow_le_pow_right (by decide) (by omega))
  · exact .inr (Nat.pow_le_pow_right (by decide) (by omega))

theorem depth_cover (hg : 1 ≤ g) (hn : g ≤ w) (hn' : w < 2*W)
    (hW : 2 ^ Nat.log 2 W = W) : ∃ l, depth g W l ≤ w ∧ w < 2 * depth g W l := by
  have h₁ := Nat.log_mono_right (b := 2) hn
  have h₂ : Nat.log 2 w < Nat.log 2 W + 1 := Nat.log_lt_of_lt_pow (by omega)
    (by rw [pow_succ', hW]; exact hn')
  let l : Fin (levels g W) := ⟨Nat.log 2 w - Nat.log 2 g, by unfold levels; omega⟩
  refine ⟨l, ?_⟩
  have he : depth g W l = 2^(Nat.log 2 w) := by
    unfold depth l
    rw [Nat.add_sub_cancel' h₁]
  rw [he, ← pow_succ']
  exact ⟨Nat.pow_log_le_self _ (by omega), Nat.lt_pow_succ_log_self (by decide) _⟩

theorem Scales.log_levels (h : Scales A R r g W) :
    (levels g W : ℝ) + 1 ≤ (6 / Real.log 2) * Real.log r := by
  have hg : (0:ℝ) < g := Nat.cast_pos.mpr h.first
  have hr : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by have := h.order; omega)
  have hr₀ : (0:ℝ) < r := by linarith
  have h₁ : 2 ^ levels g W * g = 2 * W := by
    calc 2 ^ levels g W * g = 2 ^ levels g W * 2 ^ Nat.log 2 g := by rw [h.first_eq]
      _ = 2 * W := by
        rw [← pow_add, show levels g W + Nat.log 2 g = Nat.log 2 W + 1 from by
          have := Nat.log_mono_right (b := 2) h.le
          unfold levels
          omega, pow_succ', h.last_eq]
  have h₂ : (2:ℝ) ^ levels g W = 2 * ((W:ℝ)/g) := by
    rw [← mul_div_assoc, eq_div_iff hg.ne']
    exact_mod_cast h₁
  have h₃ := Real.log_le_log (show (0:ℝ) < 2^levels g W by positivity)
    (h₂.trans_le (mul_le_mul_of_nonneg_left h.spread (by norm_num)))
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₃
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [mul_right_comm _ (Real.log _), div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  push_cast at h₃
  linarith [Real.log_le_log (by norm_num) hr]

theorem ideal_le (hε : 0 ≤ ε) (hw : 1 ≤ w) (hw' : w ≤ R) :
    ideal ε R w ≤ w :=
  mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos
    ((one_le_div (Nat.cast_pos.mpr hw)).mpr (Nat.cast_le.mpr hw')) (neg_nonpos.mpr hε))

theorem side_le (hε : 0 ≤ ε) (hw : 1 ≤ w) (hw' : w ≤ R) : side ε R w ≤ w :=
  Nat.cast_le (α := ℝ) |>.mp ((dyadic_max _).trans (max_le (cast_one hw) (ideal_le hε hw hw')))

theorem side_small (h : side ε R w ≠ 1) : (side ε R w : ℝ) ≤ ideal ε R w := by
  have h₀ : 1 < side ε R w := (one_dyadic _).lt_of_ne h.symm
  exact le_of_not_gt fun h' => (max_lt (show (1:ℝ) < side ε R w by exact_mod_cast h₀) h').not_ge
    (dyadic_max _)

theorem side_dvd (hε : 0 ≤ ε) (hw : 1 ≤ w) (hw' : w ≤ R) (hm : ∃ i, w = 2^i) :
    side ε R w ∣ w := by
  obtain ⟨i, rfl⟩ := hm
  exact pow_two_divides (side_le hε hw hw')

theorem ideal_eq (hR : 1 ≤ R) (hw : 1 ≤ w) (ε : ℝ) :
    ideal ε R w / R = ((w:ℝ)/R)^(1+ε) := by
  have hR₀ : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hw₀ : (0:ℝ) < w := Nat.cast_pos.mpr hw
  rw [ideal, Real.rpow_add (by positivity), Real.rpow_one,
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
