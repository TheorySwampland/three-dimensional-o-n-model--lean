module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-! Compare the time spent near a mark with the time spent near an endpoint. The form of one mark is nonpositive on combinations of a plain leg and a marked leg which miss the site, and the second moment of a real time is at least the square of its mean. The two bounds meet, so a composite leg equals a multiple of the plain leg. A second window shares the same multiple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed

variable {A J c n s : ℝ}

/-- The two bounds force equality in the first and second near marks. -/
theorem meet (hJ : 0 < J) (hn : c^2*J - 2*c*n + s ≤ 0) (ht : n^2 ≤ J*s) :
    n = c*J ∧ s = c^2*J := by
  have hz : (n-c*J)^2 ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left hn hJ.le
    rw [mul_zero] at h
    linarith only [h,ht,show (n-c*J)^2 = J*(c^2*J-2*c*n) + n^2 by ring,
      show J*(c^2*J-2*c*n+s) = J*(c^2*J-2*c*n)+J*s by ring]
  have he : n = c*J := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hz (sq_nonneg _)))
  refine ⟨he,le_antisymm ?_ ?_⟩
  · rw [he] at hn
    linarith only [hn]
  · refine le_of_mul_le_mul_left ?_ hJ
    rw [he] at ht
    linarith only [ht]

/-- A quadratic which is nonpositive on a half line and vanishes at its end has
nonpositive slope there. -/
theorem slope {u v : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t*u + t^2*v ≤ 0) : u ≤ 0 := by
  by_contra! hu
  have hs : 0 < |v|+1 := by positivity
  have ht : 0 < u/(2*(|v|+1)) := by positivity
  have he := h _ ht.le
  have hv := neg_abs_le v
  have hm : u/(2*(|v|+1)) * (|v|+1) = u/2 := by field_simp
  have hb : 0 < u + u/(2*(|v|+1)) * v := by
    have := mul_le_mul_of_nonneg_left (show -(|v|+1) ≤ v by linarith only [hv]) ht.le
    linarith only [this,hm,hu,show u/(2*(|v|+1)) * -(|v|+1) = -(u/(2*(|v|+1)) * (|v|+1)) by ring]
  have := mul_pos ht hb
  linarith only [he,this,show u/(2*(|v|+1)) * (u + u/(2*(|v|+1)) * v) =
    u/(2*(|v|+1)) * u + (u/(2*(|v|+1)))^2 * v by ring]

/-- One mark at a common site read by two windows and by their sum. The mean time
near the site does not depend on the window, and the mixed near mark follows. -/
theorem common {Aa Ab Jaa Jab Jbb ca cb cw nab nba : ℝ}
    (ha : 0 < Aa) (hb : 0 < Ab) (haa : 0 < Jaa) (hbb : 0 < Jbb)
    (hr : Ab^2*Jaa - 2*Aa*Ab*Jab + Aa^2*Jbb ≤ 0)
    (hw : cw*(Aa+Ab) = ca*Aa + cb*Ab)
    (hs : ca*Jaa + nab + nba + cb*Jbb = cw*(Jaa+2*Jab+Jbb))
    (h₁ : cb*Jab ≤ nab) (h₂ : ca*Jab ≤ nba) (he : nab = nba) :
    ca = cb ∧ nab = cb*Jab := by
  have hAw : 0 < Aa+Ab := add_pos ha hb
  have hp := mul_pos ha hb
  have hJ : 0 < Jab := by
    have h1 := mul_pos (pow_pos hb 2) haa
    have h2 := mul_pos (pow_pos ha 2) hbb
    by_contra! hj
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*Aa*Ab by linarith only [hp]) hj
    linarith only [hr,h1,h2,this]
  have hs' : (Aa+Ab)*(ca*Jaa + nab + nba + cb*Jbb) =
      (ca*Aa+cb*Ab)*(Jaa+2*Jab+Jbb) := by rw [hs,← hw]; ring
  have hd : ca = cb := by
    rcases lt_trichotomy ca cb with h | h | h
    · exfalso
      have hm := mul_le_mul_of_nonneg_left (show 2*(cb*Jab) ≤ nab+nba by linarith only [h₁,he]) hAw.le
      have hk : 0 ≤ Ab*Jaa - Aa*Jbb - 2*Aa*Jab := by
        refine nonneg_of_mul_nonneg_right ?_ (sub_pos.mpr h)
        linarith only [hm,hs',show (cb-ca)*(Ab*Jaa - Aa*Jbb - 2*Aa*Jab) =
          (ca*Aa+cb*Ab)*(Jaa+2*Jab+Jbb) - (Aa+Ab)*(ca*Jaa+cb*Jbb) - (Aa+Ab)*(2*(cb*Jab)) by ring]
      linarith only [hr,mul_nonneg hb.le hk,mul_pos hp hbb,mul_pos (pow_pos ha 2) hbb,
        show Ab*(Ab*Jaa - Aa*Jbb - 2*Aa*Jab) = Ab^2*Jaa - Aa*Ab*Jbb - 2*Aa*Ab*Jab by ring]
    · exact h
    · exfalso
      have hm := mul_le_mul_of_nonneg_left (show 2*(ca*Jab) ≤ nab+nba by linarith only [h₂,he]) hAw.le
      have hk : 0 ≤ Aa*Jbb - Ab*Jaa - 2*Ab*Jab := by
        refine nonneg_of_mul_nonneg_right ?_ (sub_pos.mpr h)
        linarith only [hm,hs',show (ca-cb)*(Aa*Jbb - Ab*Jaa - 2*Ab*Jab) =
          (ca*Aa+cb*Ab)*(Jaa+2*Jab+Jbb) - (Aa+Ab)*(ca*Jaa+cb*Jbb) - (Aa+Ab)*(2*(ca*Jab)) by ring]
      linarith only [hr,mul_nonneg ha.le hk,mul_pos hp haa,mul_pos (pow_pos hb 2) haa,
        show Aa*(Aa*Jbb - Ab*Jaa - 2*Ab*Jab) = Aa^2*Jbb - Aa*Ab*Jaa - 2*Aa*Ab*Jab by ring]
  refine ⟨hd,le_antisymm ?_ h₁⟩
  subst hd
  have hc : cw = ca := by
    refine mul_right_cancel₀ hAw.ne' ?_
    rw [hw]; ring
  rw [hc] at hs
  linarith only [hs,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Speed
end
