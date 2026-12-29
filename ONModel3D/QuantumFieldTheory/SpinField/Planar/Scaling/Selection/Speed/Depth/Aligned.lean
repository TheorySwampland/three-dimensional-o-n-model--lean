module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the same outer depth when a chain is advanced. The lower
Lipschitz envelope still dominates every fixed multiple of the speed
window, even when the original diagonal choices jump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter Real
open Meet (PositiveScale window)

variable {l : Filter ℕ} {w μ : ℕ → ℝ} {K : ℝ}
    (h : Uniform l w K) (hw : PositiveScale l w)
    (hr : Reserve l w) (hK : 1 ≤ K) (hn : ∀ n, 0 < w n)

include h hw hr hK hn

theorem Uniform.windows {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in l, ∀ m, (Nat.dist n m : ℝ) ≤ (1 / c) * window w n →
      window w n ≤ 2 * window w m := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hg := h.growth hw hr hK (fun n => (hn n).le) (div_pos hc (by norm_num : (0:ℝ)<4)) (1/c)
  filter_upwards [hg,hw.window_top.eventually_ge_atTop (4 * log K)] with n hg' hk' m hm
  have hs := log_le_log (hn _) (hg' m hm).1
  rw [log_mul (mul_pos hk (hn _)).ne' (exp_pos _).ne',log_mul hk.ne' (hn _).ne',log_exp] at hs
  have he := mul_le_mul_of_nonneg_left hm hc.le
  rw [← mul_assoc,mul_one_div_cancel hc.ne',one_mul] at he
  unfold window at hk' he ⊢
  linarith only [hs,hk',he]

/-- There is a simultaneous depth with a unit bound on the change
per step. The prescribed time ceiling is inherited unchanged. -/
theorem Uniform.aligned [l.IsCountablyGenerated] (hl : l ≤ atTop)
    (hm : ∀ᶠ n in l, 0 ≤ μ n) (ho : window w =o[l] μ) :
    ∃ D : ℕ → ℝ, Common l w D ∧ (∀ᶠ n in l, D n ≤ μ n) ∧
      ∀ n m, D n ≤ (Nat.dist n m : ℝ) + D m := by
  obtain ⟨B,hB,hb,hi⟩ := hr.diagonal hw hl hm ho
  let f (n m : ℕ) := (Nat.dist n m : ℝ) + max 0 (B m)
  let D (n : ℕ) := ⨅ m, f n m
  have hf (n m) : 0 ≤ f n m := add_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  have hd (n) : 0 ≤ D n := le_ciInf (hf n)
  have he (n m) : D n ≤ f n m := ciInf_le (show BddBelow (Set.range (f n)) from
    ⟨0,by rintro _ ⟨i,rfl⟩; exact hf n i⟩) m
  have hu : ∀ᶠ n in l, D n ≤ B n := hB.mono fun n h' => by
    simpa only [f,Nat.dist_self,Nat.cast_zero,zero_add,max_eq_right h'.1] using he n n
  refine ⟨D,⟨Eventually.of_forall hd,?_,fun P hp =>
      (hu.and (hi P hp)).mono fun _ h' => h'.1.trans h'.2⟩,
    (hu.and hB).mono fun _ h' => h'.1.trans h'.2.2,?_⟩
  · apply IsLittleO.of_bound
    intro c hc
    have hb' : ∀ᶠ m in l, window w m ≤ c / 2 * max 0 (B m) := by
      filter_upwards [hB,hb.bound (half_pos hc)] with m hm' hb'
      rw [max_eq_right hm'.1]
      rw [Real.norm_of_nonneg hm'.1] at hb'
      exact (le_abs_self _).trans hb'
    filter_upwards [h.windows hw hr hK hn hc,hr.all hw hb' (1/c),hw.large]
      with n hg hall hw'
    rw [Real.norm_of_nonneg (zero_le_one.trans hw'),Real.norm_of_nonneg (hd n),
      ← div_le_iff₀' hc,div_eq_inv_mul,← one_div]
    refine le_ciInf fun m => ?_
    rcases le_total ((1/c)*window w n) (Nat.dist n m:ℝ) with hu' | hm'
    · exact hu'.trans (le_add_of_nonneg_right (le_max_left _ _))
    have hl' : window w n ≤ c * max 0 (B m) := by
      linarith only [hg m hm',hall m hm']
    rw [one_div,← div_eq_inv_mul,div_le_iff₀' hc]
    exact hl'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hc.le)
  intro n m
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun i => ?_
  rw [sub_le_iff_le_add']
  have ht := (Nat.cast_le (α := ℝ)).mpr (Nat.dist.triangle_inequality n m i)
  rw [Nat.cast_add] at ht
  exact (he n i).trans (by unfold f; rw [← add_assoc]; exact add_le_add_left ht _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
