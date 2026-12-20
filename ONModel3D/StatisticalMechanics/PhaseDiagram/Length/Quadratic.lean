module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FunProp

/-! A separating quadratic zonal harmonic for two magnetization lengths.
At the positive root for the shorter length the longer reading is
strictly negative. For zero length the same choice gives zero height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

def second (N : ℕ+) (t : ℝ) : ℝ := ((N.val : ℝ) * t^2 - 1) / ((N.val : ℝ) - 1)

theorem continuous_second (N : ℕ+) : Continuous (second N) := by
  unfold second
  fun_prop

theorem second_scale (N : ℕ+) (r m : ℝ) :
    second N (r / Real.sqrt N.val / m) = ((r/m)^2 - 1) / ((N.val : ℝ) - 1) := by
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.property
  rw [second,div_right_comm,div_pow _ (Real.sqrt N.val),Real.sq_sqrt hN.le,mul_div_cancel₀ _ hN.ne']

theorem exists_second_separation {N : ℕ+} {r m A a : ℝ} (hN : 1 < N.val)
    (hr : 0 ≤ r) (hrm : r < m) (hA : 0 < A) (ha : 0 ≤ a) (hz : r = 0 → a = 0) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ r ∧ b < m ∧ (0 < r → b ∈ Set.Ioo 0 r) ∧
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * (A * second N (b/m)) < ε * (a * second N (b/r)) := by
  have hn : 1 < (N.val : ℝ) := by exact_mod_cast hN
  have hs : 1 < Real.sqrt N.val := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hn
  have hs₀ := zero_lt_one.trans hs
  have hb := div_le_self hr hs.le
  refine ⟨r / Real.sqrt N.val,div_nonneg hr hs₀.le,hb,hb.trans_lt hrm,
    fun h => ⟨div_pos h hs₀,div_lt_self h hs⟩,1,.inl rfl,?_⟩
  rw [one_mul,one_mul,second_scale,second_scale]
  have hm := hr.trans_lt hrm
  have hsq : (r/m)^2 < 1 := pow_lt_one₀ (div_nonneg hr hm.le) ((div_lt_one hm).mpr hrm) two_ne_zero
  refine (mul_neg_of_pos_of_neg hA (div_neg_of_neg_of_pos (sub_neg.mpr hsq)
    (sub_pos.mpr hn))).trans_le ?_
  rcases hr.eq_or_lt with h | h
  · rw [hz h.symm,zero_mul]
  · apply mul_nonneg ha
    rw [div_self h.ne',one_pow,sub_self,zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
