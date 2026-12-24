module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Arrival
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Phase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! The estimate for the paths in an ordered phase, with a power of the radius as the
factor and a stretched exponential for the exits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory
open Color hiding climb
open Mark (Axes)
open Retain (HasRetainedSet)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The mean square of a solution is paid by the retained set, the source and the
rare exits. -/
theorem arrives (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : HasRetainedSet β E ν t) : Arrives β E ν t := by
  obtain ⟨C, c, hc, hb⟩ := ht.small
  let g := Real.exp (Real.pi / 2)
  have hg : 0 < g := Real.exp_pos _
  let T := 1 + g * (6 * β)
  have hT : 0 < T := by positivity
  refine ⟨g * 15625 * (2 * T + g + T * Real.sqrt |C|), c / 2, half_pos hc, 6,
    fun x d hd V s M hV hs hM hsM hr => ?_⟩
  set S := move x (box d) with hS
  set B := move x (box (d + 1)) with hB
  have h := (walks hβ hν ha).square_le hβ (ae_inner hβ hν ha) ht.stationary hb
    (ball_mono x d.le_succ) (adjacent_ball x d) (center_mem x d) (l := d)
    (fun y _ hy => dist_of_notMem hy) hV hs hM hsM fun y hy η hη => hr y hy η hη
  refine h.trans ?_
  let k (y : Site) := ∫ η, (if y ∈ Retain.kept β E t η then V y η ^ 2 else 0) ∂(shade E ν).toMeasure
  let q (y : Site) := ∫ η, speed β E y η * s y η ^ 2 ∂(shade E ν).toMeasure
  let f (y : Site) := ∫ η, V y η ^ 4 ∂(shade E ν).toMeasure
  let e := Real.exp (-(c / 2 * (d:ℝ) ^ (1/4 : ℝ)))
  have hk (y : Site) : 0 ≤ k y := integral_nonneg fun η => by
    dsimp only
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hq (y : Site) : 0 ≤ q y :=
    integral_nonneg fun η => mul_nonneg (speed_nonneg hβ.le E y η) (sq_nonneg _)
  have hf (y : Site) : 0 ≤ f y := integral_nonneg fun η => by positivity
  have hK : 0 ≤ ∑ y ∈ B, k y := Finset.sum_nonneg fun y _ => hk y
  have hQ : 0 ≤ ∑ y ∈ S, q y := Finset.sum_nonneg fun y _ => hq y
  let F := Real.sqrt (∑ y ∈ B, f y)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have he : 0 < e := Real.exp_pos _
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hb1 : (1:ℝ) ≤ B.card := one_le_card_ball x (d + 1)
  have hbd : (B.card : ℝ) ≤ 125 * (d:ℝ) ^ 3 := card_ball_succ_le x hd
  have hb0 : (0:ℝ) ≤ B.card := zero_le_one.trans hb1
  have hbb : (B.card : ℝ) ≤ B.card * B.card := le_mul_of_one_le_left hb0 hb1
  have hbq : (B.card : ℝ) * B.card ≤ 15625 * (d:ℝ) ^ 6 := by
    refine (mul_le_mul hbd hbd hb0 (by positivity)).trans_eq (by ring)
  have hx : 1 + g * B.card * (6 * β) ≤ T * B.card := by
    have h1 : T * B.card = B.card + g * B.card * (6 * β) := by ring
    linarith
  have hr1 : Real.sqrt (C * Real.exp (-(c * (d:ℝ) ^ (1/4 : ℝ)))) ≤ Real.sqrt |C| * e := by
    have h1 : e = Real.sqrt (Real.exp (-(c * (d:ℝ) ^ (1/4 : ℝ)))) := by
      rw [← Real.exp_half]
      exact congrArg Real.exp (by ring)
    rw [h1, ← Real.sqrt_mul (abs_nonneg C)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have h1 : 2 * (1 + g * B.card * (6 * β)) * ∑ y ∈ B, k y ≤
      B.card * B.card * (2 * T * ∑ y ∈ B, k y) := by
    calc _ ≤ 2 * (T * (B.card * B.card)) * ∑ y ∈ B, k y := by
          gcongr
          exact hx.trans (mul_le_mul_of_nonneg_left hbb hT.le)
      _ = _ := by ring
  have h2 : g * B.card * ∑ y ∈ S, B.card * q y = B.card * B.card * (g * ∑ y ∈ S, q y) := by
    rw [← Finset.mul_sum]
    ring
  have h3 : ∑ y ∈ B \ S, (1 + g * B.card * (6 * β)) *
      (Real.sqrt (C * Real.exp (-(c * (d:ℝ) ^ (1/4 : ℝ)))) * Real.sqrt (f y)) ≤
        B.card * B.card * (T * Real.sqrt |C| * (e * F)) := by
    refine (Finset.sum_le_card_nsmul _ _ (T * B.card * (Real.sqrt |C| * e * F))
      fun y hy => ?_).trans ?_
    · refine mul_le_mul hx (mul_le_mul hr1 (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
        (by positivity)) (by positivity) (by positivity)
      exact Finset.single_le_sum (f := f) (fun y _ => hf y) (Finset.mem_sdiff.mp hy).1
    · rw [nsmul_eq_mul]
      have h4 : ((B \ S).card : ℝ) ≤ B.card :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
      calc _ ≤ (B.card : ℝ) * (T * B.card * (Real.sqrt |C| * e * F)) := by gcongr
        _ = _ := by ring
  have h5 : 0 ≤ 2 * T * ∑ y ∈ B, k y + g * ∑ y ∈ S, q y + T * Real.sqrt |C| * (e * F) := by
    positivity
  calc _ ≤ g * (B.card * B.card * (2 * T * ∑ y ∈ B, k y) +
        B.card * B.card * (g * ∑ y ∈ S, q y) +
          B.card * B.card * (T * Real.sqrt |C| * (e * F))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2.le) h3) hg.le
    _ = g * (B.card * B.card * (2 * T * ∑ y ∈ B, k y + g * ∑ y ∈ S, q y +
          T * Real.sqrt |C| * (e * F))) := by ring
    _ ≤ g * (15625 * (d:ℝ) ^ 6 * (2 * T * ∑ y ∈ B, k y + g * ∑ y ∈ S, q y +
          T * Real.sqrt |C| * (e * F))) := by gcongr
    _ ≤ g * (15625 * (d:ℝ) ^ 6 * ((2 * T + g + T * Real.sqrt |C|) * (∑ y ∈ B, k y +
          ∑ y ∈ S, q y + e * F))) := by
        have h6 : 0 ≤ T * Real.sqrt |C| := by positivity
        have h7 : 0 ≤ e * F := by positivity
        gcongr
        nlinarith [mul_nonneg hT.le hQ, mul_nonneg hT.le h7, mul_nonneg hg.le hK,
          mul_nonneg hg.le h7, mul_nonneg h6 hK, mul_nonneg h6 hQ]
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
