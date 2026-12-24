module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Plane
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Current conservation gives the normal twist symbol two powers of decay
in the normal momentum, uniformly down to zero tangential momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Fin 3 → Fin 3 → Momentum → ℂ}

theorem reads_second (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j))
    (i j : Fin 3) :
    Reads (fun y => twist β ν T T i j y - twist β ν T T i j (y - Pi.single j 1) -
        twist β ν T T i j (y + Pi.single i 1) +
          twist β ν T T i j (y + Pi.single i 1 - Pi.single j 1))
      (fun k => (1 - wave (-Pi.single j 1) k) * (1 - wave (Pi.single i 1) k) *
        (phase (midpoint i j) k * F i j k)) := by
  have h := reads_of_symbol (hF i j)
  refine (((h.sub (h.shift (-Pi.single j 1))).sub (h.shift (Pi.single i 1))).add
    (h.shift (Pi.single i 1 + -Pi.single j 1))).of_eq
      (fun x => by simp only [sub_eq_add_neg,add_assoc]) fun k => ?_
  rw [wave_add]
  ring

/-- On the axis plane only one tangential component feeds the normal one. -/
theorem normal_identity (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T)
    (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j))
    {k : Momentum} (hk : k ∈ interior (cube 3)) (h0 : k ≠ 0) (h2 : k 2 = 0) :
    ((2 - 2 * Real.cos (k 0) : ℝ) : ℂ) * F 0 0 k =
      ((2 - 2 * Real.cos (k 1) : ℝ) : ℂ) * F 1 1 k := by
  have hc (i j : Fin 3) : ContinuousAt (F i j) k := symbol_continuousAt (hF i j) hk h0
  have hm (i : Fin 3) : midpoint i i = 0 := by
    funext l
    simp [midpoint]
  have hl := (reads_of_symbol (hF 0 0)).difference 0
  have hr := (Reads.sum Finset.univ fun i : Fin 2 => Reads.sum Finset.univ fun j : Fin 2 =>
    reads_second hF i.succ j.succ).congr (twist_second (β := β) ht hg hT)
  have h := hl.unique hr hk (by
    have := (continuous_phase (midpoint 0 0)).continuousAt (x := k)
    exact (by fun_prop : Continuous fun k : Momentum =>
      ((2 - 2 * Real.cos (k 0) : ℝ) : ℂ)).continuousAt.mul (this.mul (hc 0 0))) (by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ((continuous_const.sub (continuous_wave _)).mul
      (continuous_const.sub (continuous_wave _))).continuousAt.mul
        ((continuous_phase _).continuousAt.mul (hc _ _)))
  have hw (n : ℤ) : wave (Pi.single (2 : Fin 3) n) k = 1 := by simp [wave_single,h2]
  simp only [Fin.sum_univ_two,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,← Pi.single_neg,hw,
    sub_self,mul_zero,zero_mul,add_zero,hm,phase_zero,one_mul] at h
  rw [h]
  have hp := wave_pair 1 k
  have hq : wave (Pi.single (1 : Fin 3) (-1)) k * wave (Pi.single 1 1) k = 1 := by
    rw [← wave_add,← Pi.single_add]
    simp [wave_zero]
  rw [← Pi.single_neg] at hp
  push_cast at hp ⊢
  linear_combination F 1 1 k * hq - F 1 1 k * hp

theorem normal_decay (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hT : T.adjoint = -T)
    (hF : ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j)) {C : ℝ}
    (hC : ∀ i, ∀ k ∈ zone, k ≠ 0 → ‖F i i k‖ ≤ C) {s t : ℝ}
    (hs : s ∈ Set.Ioo 0 Real.pi) (ht' : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    (s ^ 2 + t ^ 2) * ‖F 0 0 (Fin.cons t ![s,0])‖ ≤ 4 * C * s ^ 2 := by
  set k : Momentum := Fin.cons t ![s,0]
  have hk : k ∈ interior (cube 3) := by
    rw [interior_cube]
    intro i _
    fin_cases i
    · exact ht'
    · exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans hs.1,hs.2⟩
    · exact ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
  have h0 : k ≠ 0 := fun h => hs.1.ne' (congrFun h 1)
  have he := congrArg norm (normal_identity ht hg hT hF hk h0 rfl)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [Real.cos_le_one (k 0)]),
    Real.norm_of_nonneg (by linarith [Real.cos_le_one (k 1)])] at he
  change (2 - 2 * Real.cos t) * _ = (2 - 2 * Real.cos s) * _ at he
  have hl := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨ht'.1.le,ht'.2.le⟩)
  have hu := Real.one_sub_sq_div_two_le_cos (x := s)
  have h1 := hC 0 k (interior_subset hk) h0
  have h2 := hC 1 k (interior_subset hk) h0
  have hq : t ^ 2 ≤ 3 * (2 - 2 * Real.cos t) := by
    have hp : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
    have hc : 1 / 12 * t ^ 2 ≤ 1 / Real.pi ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hp) (sq_nonneg t)
    have hd : 2 / Real.pi ^ 2 * t ^ 2 = 2 * (1 / Real.pi ^ 2 * t ^ 2) := by ring
    rw [hd] at hl
    linarith only [hl,hc]
  have ha : t ^ 2 * ‖F 0 0 k‖ ≤ 3 * (s ^ 2 * C) := by
    refine (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans ?_
    rw [mul_assoc,he]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact mul_le_mul (by linarith only [hu]) h2 (norm_nonneg _) (sq_nonneg s)
  have hb := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
  linarith only [ha,hb]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
