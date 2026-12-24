module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Smooth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Orthogonal
import Mathlib.Analysis.Calculus.MeanValue

/-! Smoothing a bounded reading of independent projected spins changes its mean
by the square of the noise scale times the square root of the number of sites,
uniform-phase-diagram/center/smooth.md, (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity

variable {I : Type*} {N : ℕ+} {i j : Fin N} {k : I → Fin N → ℝ}

/-- The axis of the plane with a given label. -/
def axis (i j : Fin N) (b : Fin 2) : Fin N := if b = 0 then i else j

theorem axis_mem (i j : Fin N) (b : Fin 2) : axis i j b = i ∨ axis i j b = j := by
  unfold axis
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

theorem axis_injective (hij : i ≠ j) : Function.Injective (axis i j) := by
  intro b c h
  fin_cases b <;> fin_cases c <;> simp_all [axis, hij.symm]

/-- The coordinates in the plane. -/
def plane (i j : Fin N) (σ : I → Spin N) (x : I × Fin 2) : ℝ := (σ x.1).val (axis i j x.2)

theorem continuous_plane (i j : Fin N) : Continuous (plane (I := I) i j) :=
  continuous_pi fun x => continuous_coord x.1 _

variable [Fintype I]

theorem continuous_reading (w : Wave (I × Fin 2)) (i j : Fin N) :
    Continuous fun σ : I → Spin N => w.value (plane i j σ) :=
  w.continuous_value.comp (continuous_plane i j)

variable [DecidableEq I]

theorem lift_wave (hij : i ≠ j) (w : Wave (I × Fin 2)) (t : I) (b : Fin 2) :
    Lift i j (axis i j b) t (fun σ => w.value (plane i j σ))
      (fun σ => radius i j t σ * (w.slope (t,b)).value (plane i j σ)) := by
  classical
  have hc (x : I × Fin 2) : Lift i j (axis i j b) t (fun σ : I → Spin N => plane i j σ x)
      (fun σ => if x = (t,b) then radius i j t σ else 0) := by
    obtain ⟨s, c⟩ := x
    by_cases hs : s = t
    · subst s
      by_cases hb : c = b
      · subst c
        exact (lift_self hij (axis_mem i j b)).congr fun σ => by simp
      · exact (lift_plane (fun h => hb (axis_injective hij h).symm) (axis_mem i j c)).congr
          fun σ => by simp [hb]
    · exact (lift_other hs _).congr fun σ => by simp [hs]
  have ha (m : w.Index) : Lift i j (axis i j b) t (fun σ : I → Spin N => w.angle m (plane i j σ))
      (fun σ => w.freq m (t,b) * radius i j t σ) := by
    refine ((Lift.sum Finset.univ fun x _ => (hc x).const_mul (w.freq m x)).add
      (Lift.const (w.phase m))).congr fun σ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero]
  have hp (m : w.Index) : Continuous fun σ : I → Spin N => w.angle m (plane i j σ) :=
    (continuous_finsetSum _ fun x _ => continuous_const.mul
      ((continuous_apply x).comp (continuous_plane i j))).add continuous_const
  refine (Lift.sum Finset.univ fun m _ => ((ha m).comp (f := Real.cos)
    (f' := fun x => -Real.sin x) (fun σ => Real.hasDerivAt_cos _)
      (Real.continuous_sin.comp (hp m)).neg).const_mul (w.coeff m)).congr fun σ => ?_
  rw [Wave.slope_value, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem mean_sum {κ : Type*} {H : (I → Spin N) → ℝ} (hH : Continuous H) (S : Finset κ)
    (f : κ → (I → Spin N) → ℝ) (hf : ∀ x, Continuous (f x)) :
    mean H (fun σ => ∑ x ∈ S, f x σ) = ∑ x ∈ S, mean H (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact mean_const hH 0
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    rw [mean_add _ (hf x) (continuous_finsetSum _ fun y _ => hf y) hH, ih]

/-- The mean of the Laplacian of a bounded wave. -/
theorem abs_mean_laplacian_le (hN : 12 ≤ N.val) (hij : i ≠ j) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ t, ∑ c, k t c ^ 2 ≤ B^2) (w : Wave (I × Fin 2)) {A : ℝ} (hA : ∀ u, |w.value u| ≤ A) :
    |mean (potential k) (fun σ => ∑ x, ((w.slope x).slope x).value (plane i j σ))| ≤
      A * Real.sqrt (Fintype.card I) * siteBound N B := by
  have hp := continuous_potential k
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hw := continuous_reading w i j
  have hc (x) := continuous_reading ((w.slope x).slope x) i j
  let K : ℝ := ((N : ℕ) + B^2) * ∑ x : I × Fin 2, 2 * ((w.slope x).slope x).mass
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ =>
    mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hmain (ε : ℝ) (hε : 0 < ε) :
      |mean (potential k) (fun σ => ∑ x, ((w.slope x).slope x).value (plane i j σ))| ≤
        A * Real.sqrt (Fintype.card I) * siteBound N B + ε * K := by
    have hf (t : I) := continuous_fraction (I := I) (N := N) (t := t) hij hε
    have hv (t : I) := continuous_inverse (I := I) (N := N) (t := t) hij hε
    have hs (t : I) (b : Fin 2) : mean (potential k) (fun σ => fraction ε i j t σ ^ 2 *
        ((w.slope (t,b)).slope (t,b)).value (plane i j σ)) = mean (potential k) (fun σ =>
          w.value (plane i j σ) * score ε i j (axis i j b) k t σ) :=
      mean_score hij (axis_mem i j b) hε hw (continuous_reading _ i j) (hc (t,b))
        (lift_wave hij w t b) (lift_wave hij (w.slope (t,b)) t b)
    have h1 : ∑ x : I × Fin 2, mean (potential k) (fun σ => fraction ε i j x.1 σ ^ 2 *
        ((w.slope x).slope x).value (plane i j σ)) =
        mean (potential k) (fun σ => w.value (plane i j σ) * ∑ t, siteScore ε i j k t σ) := by
      simp only [Finset.mul_sum]
      rw [mean_sum hp Finset.univ (fun t σ => w.value (plane i j σ) * siteScore ε i j k t σ)
        fun t => hw.mul (continuous_siteScore hij hε k), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fin.sum_univ_two, hs t 0, hs t 1, ← mean_add _
        (F := fun σ => w.value (plane i j σ) * score ε i j (axis i j 0) k t σ)
        (G := fun σ => w.value (plane i j σ) * score ε i j (axis i j 1) k t σ)
        (hw.mul (continuous_score hij hε k)) (hw.mul (continuous_score hij hε k)) hp]
      simp only [siteScore, mul_add, axis, ite_true, one_ne_zero, ite_false]
    have h2 (x : I × Fin 2) : |mean (potential k) (fun σ =>
        ((w.slope x).slope x).value (plane i j σ)) - mean (potential k) (fun σ =>
          fraction ε i j x.1 σ ^ 2 * ((w.slope x).slope x).value (plane i j σ))| ≤
        ε * (((N : ℕ) + B^2) * (2 * ((w.slope x).slope x).mass)) := by
      have hm0 : 0 ≤ ((w.slope x).slope x).mass := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [← mean_sub _ (G := fun σ => fraction ε i j x.1 σ ^ 2 *
        ((w.slope x).slope x).value (plane i j σ)) (hc x) (((hf x.1).pow 2).mul (hc x)) hp]
      have hle (σ : I → Spin N) : |((w.slope x).slope x).value (plane i j σ) -
          fraction ε i j x.1 σ ^ 2 * ((w.slope x).slope x).value (plane i j σ)| ≤
          2 * ε * ((w.slope x).slope x).mass * inverse ε i j x.1 σ ^ 1 := by
        have h3 := fraction_mem (t := x.1) hij hε σ
        have h4 : 1 - fraction ε i j x.1 σ = ε * inverse ε i j x.1 σ := by
          have := denom_ne (t := x.1) hij hε σ
          unfold fraction inverse
          field_simp
          ring
        have h5 : 0 ≤ 1 - fraction ε i j x.1 σ ^ 2 := by
          have := pow_le_one₀ (n := 2) h3.1 h3.2
          linarith only [this]
        have h6 : 1 - fraction ε i j x.1 σ ^ 2 ≤ 2 * (1 - fraction ε i j x.1 σ) := by
          linarith only [sq_nonneg (1 - fraction ε i j x.1 σ)]
        have h7 : ((w.slope x).slope x).value (plane i j σ) - fraction ε i j x.1 σ ^ 2 *
            ((w.slope x).slope x).value (plane i j σ) = (1 - fraction ε i j x.1 σ ^ 2) *
              ((w.slope x).slope x).value (plane i j σ) := by ring
        rw [h7, abs_mul, abs_of_nonneg h5, pow_one]
        calc (1 - fraction ε i j x.1 σ ^ 2) * |((w.slope x).slope x).value (plane i j σ)| ≤
              (2 * (1 - fraction ε i j x.1 σ)) * ((w.slope x).slope x).mass :=
            mul_le_mul h6 (Wave.abs_value_le _ _) (abs_nonneg _) (h5.trans h6)
          _ = _ := by rw [h4]; ring
      have hcd : Continuous fun σ : I → Spin N => ((w.slope x).slope x).value (plane i j σ) -
          fraction ε i j x.1 σ ^ 2 * ((w.slope x).slope x).value (plane i j σ) :=
        (hc x).sub (((hf x.1).pow 2).mul (hc x))
      have hcg : Continuous fun σ : I → Spin N =>
          2 * ε * ((w.slope x).slope x).mass * inverse ε i j x.1 σ ^ 1 :=
        continuous_const.mul ((hv x.1).pow 1)
      have h8 := mean_mono hp hcd hcg fun σ => (le_abs_self _).trans (hle σ)
      have h9 := mean_mono hp hcd.neg hcg fun σ => (neg_le_abs _).trans (hle σ)
      have h10 := mul_le_mul_of_nonneg_left (moment_le hN hij hε (hk x.1) (by norm_num : 1 ≤ 4))
        (by positivity : 0 ≤ 2 * ε * ((w.slope x).slope x).mass)
      rw [mean_const_mul] at h8 h9
      change mean _ (fun σ => -(((w.slope x).slope x).value (plane i j σ) -
        fraction ε i j x.1 σ ^ 2 * ((w.slope x).slope x).value (plane i j σ))) ≤ _ at h9
      rw [mean_neg] at h9
      rw [pow_one] at h10
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [h9, h10]
      · linarith only [h8, h10]
    rw [mean_sum hp Finset.univ (fun x σ => ((w.slope x).slope x).value (plane i j σ)) hc]
    have h3 := abs_mean_mul_sum_le hN hij hε hB hk hw hA0 fun σ => hA (plane i j σ)
    rw [← h1] at h3
    have h4 : |∑ x : I × Fin 2, mean (potential k) (fun σ =>
        ((w.slope x).slope x).value (plane i j σ)) - ∑ x : I × Fin 2, mean (potential k) (fun σ =>
          fraction ε i j x.1 σ ^ 2 * ((w.slope x).slope x).value (plane i j σ))| ≤ ε * K := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h2 x).trans_eq ?_)
      simp only [K, Finset.mul_sum]
    have h5 := abs_sub_abs_le_abs_sub (∑ x : I × Fin 2, mean (potential k) (fun σ =>
        ((w.slope x).slope x).value (plane i j σ))) (∑ x : I × Fin 2, mean (potential k) (fun σ =>
          fraction ε i j x.1 σ ^ 2 * ((w.slope x).slope x).value (plane i j σ)))
    linarith only [h3, h4, h5]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine (hmain (δ / (K + 1)) (by positivity)).trans ?_
  have h : δ / (K + 1) * K ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hδ]
  linarith only [h]

omit [DecidableEq I] in
theorem hasDerivAt_mean {H : (I → Spin N) → ℝ} (hH : Continuous H)
    {F G : ℝ → (I → Spin N) → ℝ} (hF : ∀ y, Continuous (F y))
    (hG : Continuous (Function.uncurry G)) (hd : ∀ y σ, HasDerivAt (fun x => F x σ) (G y σ) y)
    (y : ℝ) : HasDerivAt (fun x => mean H (F x)) (mean H (G y)) y :=
  (PhaseDiagram.Infrared.hasDerivAt_integral_compact (μ := prior I N)
    (fun y σ => F y σ * Real.exp (H σ)) (fun y σ => G y σ * Real.exp (H σ))
    (fun y => (hF y).mul hH.rexp) (hG.mul (hH.comp continuous_snd).rexp)
    (fun y σ => (hd y σ).mul_const _) y).div_const (partition H)

omit [DecidableEq I] in
theorem hasDerivAt_smooth (w : Wave (I × Fin 2)) (i j : Fin N) (k : I → Fin N → ℝ) (y : ℝ) :
    HasDerivAt (fun y => mean (potential k) (fun σ => (w.smooth fun _ => y).value (plane i j σ)))
      (y * mean (potential k) (fun σ =>
        ∑ x, (((w.smooth fun _ => y).slope x).slope x).value (plane i j σ))) y := by
  have h0 : Continuous fun p : ℝ × (I → Spin N) => (p.1, plane i j p.2) :=
    continuous_fst.prodMk ((continuous_plane i j).comp continuous_snd)
  have h1 := w.continuous_laplacian.comp h0
  have hg : Continuous (Function.uncurry fun (y : ℝ) (σ : I → Spin N) =>
      y * ∑ x, (((w.smooth fun _ => y).slope x).slope x).value (plane i j σ)) :=
    continuous_fst.mul h1
  have h := hasDerivAt_mean (continuous_potential k)
    (F := fun y σ => (w.smooth fun _ => y).value (plane i j σ))
    (fun y => continuous_reading _ i j) hg
    (fun y σ => w.hasDerivAt_scale (plane i j σ) y) y
  rwa [mean_const_mul] at h

/-- The change of the mean under smoothing at every site. -/
theorem abs_mean_smooth_sub_le (hN : 12 ≤ N.val) (hij : i ≠ j) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ t, ∑ c, k t c ^ 2 ≤ B^2) (w : Wave (I × Fin 2)) {A : ℝ} (hA : ∀ u, |w.value u| ≤ A)
    {r : ℝ} (hr : 0 ≤ r) :
    |mean (potential k) (fun σ => (w.smooth fun _ => r).value (plane i j σ)) -
        mean (potential k) (fun σ => w.value (plane i j σ))| ≤
      r^2 * (A * Real.sqrt (Fintype.card I) * siteBound N B) := by
  obtain ⟨L, hLd⟩ : ∃ L, L = A * Real.sqrt (Fintype.card I) * siteBound N B := ⟨_, rfl⟩
  rw [← hLd]
  have hbound (y : ℝ) : |mean (potential k) (fun σ =>
      ∑ x, (((w.smooth fun _ => y).slope x).slope x).value (plane i j σ))| ≤ L :=
    hLd ▸ abs_mean_laplacian_le hN hij hB hk (w.smooth fun _ => y) (Wave.abs_smooth_le hA _)
  have hderiv (y : ℝ) : HasDerivAt
      (fun y => mean (potential k) (fun σ => (w.smooth fun _ => y).value (plane i j σ)))
      (y * mean (potential k) (fun σ =>
        ∑ x, (((w.smooth fun _ => y).slope x).slope x).value (plane i j σ))) y :=
    hasDerivAt_smooth w i j k y
  have hb : ∀ y ∈ Set.Icc 0 r, ‖y * mean (potential k) (fun σ =>
      ∑ x, (((w.smooth fun _ => y).slope x).slope x).value (plane i j σ))‖ ≤ r * L := by
    intro y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_mul hy.2 (hbound y) (abs_nonneg _) hr
  have h := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (hderiv y).hasDerivWithinAt) hb (Set.left_mem_Icc.mpr hr)
      (Set.right_mem_Icc.mpr hr)
  have h0 : mean (potential k) (fun σ => (w.smooth fun _ => 0).value (plane i j σ)) =
      mean (potential k) (fun σ => w.value (plane i j σ)) :=
    congrArg (mean (potential k)) (funext fun σ => w.smooth_zero _)
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr] at h
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
