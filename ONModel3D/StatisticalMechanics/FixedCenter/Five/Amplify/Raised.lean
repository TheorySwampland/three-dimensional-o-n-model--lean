module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Definition

/-! The ordinary denominator in the price of a raised table. Altering only
the exceptional sites costs a bounded amount per site in the ordinary graph,
centerstep/transfer.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset
open Moderate.Exchange (tableGain tableGain_nonneg tableLog tableLog_lipschitz)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {d w x y : V → ℝ} {B : Finset V}

omit [Fintype V] in
theorem raised_of_mem {i : V} (hi : i ∈ B) : raised B d w i = d i :=
  piecewise_eq_of_mem _ _ _ hi

omit [Fintype V] in
theorem raised_of_notMem {i : V} (hi : i ∉ B) : raised B d w i = w i :=
  piecewise_eq_of_notMem _ _ _ hi

omit [Fintype V] in
theorem continuous_raised (B : Finset V) (d : V → ℝ) : Continuous (raised B d) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ B
  · simp only [raised_of_mem hi]
    exact continuous_const
  · simp only [raised_of_notMem hi]
    exact continuous_apply i

omit [Fintype V] in
theorem le_raised (B : Finset V) (hw : w ≤ d) : w ≤ raised B d w := by
  intro i
  by_cases hi : i ∈ B
  · rw [raised_of_mem hi]; exact hw i
  · rw [raised_of_notMem hi]

omit [Fintype V] in
theorem raised_mem (B : Finset V) (hw : w ∈ Set.Icc 0 d) : raised B d w ∈ Set.Icc 0 d := by
  refine ⟨hw.1.trans (le_raised B hw.2), fun i => ?_⟩
  by_cases hi : i ∈ B
  · rw [raised_of_mem hi]
  · rw [raised_of_notMem hi]; exact hw.2 i

theorem continuous_A (h : Network u v J D) (t : E → ℝ) (d : V → ℝ) (B : Finset V) :
    Continuous (A u v J t d B) :=
  ((Angular.continuous_F h t).comp (continuous_raised B d)).sub (Angular.continuous_F h 0)

theorem gain_le_A (h : Network u v J D) (t : E → ℝ) (B : Finset V) (hw : w ∈ Set.Icc 0 d) :
    tableGain u v J t w ≤ A u v J t d B w := by
  have hf := Angular.F_mono h t hw.1 (le_raised B hw.2)
  rw [Angular.F_eq h t w] at hf
  rw [A, Angular.F_zero]
  linarith only [hf]

theorem A_nonneg (h : Network u v J D) (t : E → ℝ) (B : Finset V) (hw : w ∈ Set.Icc 0 d) :
    0 ≤ A u v J t d B w :=
  (tableGain_nonneg h.strength _ _).trans (gain_le_A h t B hw)

theorem raised_gain_le_A (h : Network u v J D) (t : E → ℝ) (B : Finset V)
    (hw : w ∈ Set.Icc 0 d) :
    tableGain u v J t (raised B d w) ≤ A u v J t d B w := by
  have hf := Angular.F_mono h 0 hw.1 (le_raised B hw.2)
  rw [Angular.F_zero, Angular.F_zero] at hf
  rw [A, Angular.F_eq h, Angular.F_zero]
  linarith only [hf]

theorem change_sum_le (hd : Split.Box d) (hx : x ∈ Set.Icc 0 d) (hy : y ∈ Set.Icc 0 d)
    (he : ∀ i ∉ B, y i = x i) : ∑ i, |y i - x i| ≤ B.card := by
  rw [show (B.card : ℝ) = ∑ i, if i ∈ B then (1 : ℝ) else 0 by simp]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi]
    have hy0 : 0 ≤ y i := hy.1 i
    have hx1 : x i ≤ 1 := (hx.2.trans hd.small) i
    exact abs_le.mpr ⟨by linarith only [hy0, hx1],
      (sub_le_self _ (hx.1 i)).trans ((hy.2.trans hd.small) i)⟩
  · rw [ite_eq_right hi, he i hi, sub_self, abs_zero]

theorem tableLog_change_le (h : Network u v J D) (hd : Split.Box d) (hx : x ∈ Set.Icc 0 d)
    (hy : y ∈ Set.Icc 0 d) (he : ∀ i ∉ B, y i = x i) :
    tableLog u v J y - tableLog u v J x ≤ D ^ 2 / 2 * B.card := by
  have hc := tableLog_lipschitz h.off h.strength zero_le_one h.degree
    (x := x) (y := y) (fun i => ⟨hx.1 i, (hx.2.trans hd.small) i⟩)
      (fun i => ⟨hy.1 i, (hy.2.trans hd.small) i⟩)
  rw [mul_one] at hc
  exact ((le_abs_self _).trans hc).trans
    (mul_le_mul_of_nonneg_left (change_sum_le hd hx hy he) (by positivity))

theorem A_le_gain (h : Network u v J D) (hd : Split.Box d) (t : E → ℝ) (B : Finset V)
    (hw : w ∈ Set.Icc 0 d) :
    A u v J t d B w ≤ tableGain u v J t (raised B d w) + D ^ 2 / 2 * B.card := by
  have he := tableLog_change_le h hd hw (raised_mem B hw) (B := B)
    (fun _ hi => raised_of_notMem hi)
  rw [A, Angular.F_eq h, Angular.F_zero]
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
