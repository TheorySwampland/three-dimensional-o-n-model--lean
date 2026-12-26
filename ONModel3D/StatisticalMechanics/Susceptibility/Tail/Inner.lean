module

public import ONModel3D.StatisticalMechanics.Susceptibility.Tail.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Recursion

/-! Control the third moment of the transverse kernel up to a fixed radius.
An octave whose mass has a fourth-power gain costs at most an inverse
first power of its width in the third moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail

open PhaseDiagram.Decay.Radial (rad)

variable {T : Site → ℝ} {β C s D : ℝ} {a r R : ℕ}

def inside (T : Site → ℝ) (R : ℕ) : ℝ :=
  ∑' x, if rad x < R then (rad x : ℝ) ^ 3 * T x else 0

def band (T : Site → ℝ) (a : ℕ) : ℝ :=
  ∑' x, if 8 * a ≤ rad x ∧ rad x < 16 * a then T x else 0

variable (B : Kernel.CutBound β T)

include B

theorem restricted (p : ℕ) (P : Site → Prop) [DecidablePred P] :
    Summable fun x => if P x then (rad x : ℝ) ^ p * T x else 0 := by
  have hp (x) := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (rad x)) p) (B.nonneg x)
  exact Summable.of_nonneg_of_le (fun x => ite_nonneg (hp x) le_rfl)
    (fun x => by split_ifs; exact le_rfl; exact hp x) (B.moment p)

theorem inside_mono (hr : r ≤ R) : inside T r ≤ inside T R := by
  refine (restricted B 3 _).tsum_le_tsum (fun x => ?_) (restricted B 3 _)
  have hp := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (rad x)) 3) (B.nonneg x)
  split_ifs <;> first | exact hp | exact le_rfl | omega

theorem inside_le (hs : (∑' x, T x) = s) (R : ℕ) :
    inside T R ≤ (R : ℝ) ^ 3 * s := by
  rw [← hs, ← tsum_mul_left]
  refine (restricted B 3 _).tsum_le_tsum (fun x => ?_) (B.summable.mul_left _)
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hx.le) _) (B.nonneg x)
  exact mul_nonneg (by positivity) (B.nonneg x)

theorem increment (a : ℕ) :
    inside T (16*a) ≤ inside T (8*a) + (16 * (a : ℝ)) ^ 3 * band T a := by
  let P (x : Site) := 8*a ≤ rad x ∧ rad x < 16*a
  have hs : Summable fun x => if 8*a ≤ rad x ∧ rad x < 16*a then T x else 0 := by
    simpa only [pow_zero, one_mul] using restricted B 0 (fun x => 8*a ≤ rad x ∧ rad x < 16*a)
  unfold inside band
  rw [← tsum_mul_left, ← (restricted B 3 _).tsum_add (hs.mul_left _)]
  refine (restricted B 3 _).tsum_le_tsum (fun x => ?_)
    ((restricted B 3 _).add (hs.mul_left _))
  by_cases hx : rad x < 8 * a
  · rw [ite_eq_left (show rad x < 16 * a by omega), ite_eq_left hx, ite_eq_right
      (show ¬P x by unfold P; omega), mul_zero, add_zero]
  · rw [ite_eq_right hx, zero_add]
    by_cases hy : rad x < 16 * a
    · rw [ite_eq_left hy, ite_eq_left (show 8*a ≤ rad x ∧ rad x < 16*a from
        ⟨le_of_not_gt hx, hy⟩)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hy.le) _) (B.nonneg x)
    · rw [ite_eq_right hy, ite_eq_right (show ¬P x from fun h => hy h.2), mul_zero]

theorem increment_le (ha : 0 < a) (hC : band T a ≤ 3 * (C * s * (D / (a : ℝ)) ^ 4)) :
    inside T (16*a) ≤ inside T (8*a) + 12288 * C * s * D ^ 4 / a := by
  refine (increment B a).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ (16 * (a : ℝ)) ^ 3)).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tail
end
