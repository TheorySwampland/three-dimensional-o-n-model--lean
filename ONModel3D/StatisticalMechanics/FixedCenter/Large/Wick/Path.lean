module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Definition
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Convergence of the open path series and the integral equation at its first
site, uniform-phase-diagram/center/sign.md, lines 36–42. It is the series of
continuity/real-wick.md, lines 78–87, at fixed amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Set
open scoped Topology

variable {V : Type*} [DecidableEq V]

section Sweep

variable {i : V} {f g : (V → ℝ) → ℝ} {r : V → ℝ}

theorem continuous_line (i : V) (r : V → ℝ) : Continuous fun t : ℝ => update r i t :=
  continuous_const.update i continuous_id

theorem continuous_sweep (i : V) (hf : Continuous f) : Continuous (sweep i f) := by
  have h : Continuous (uncurry fun (r : V → ℝ) (t : ℝ) => f (update r i t)) :=
    hf.comp (continuous_fst.update i continuous_snd)
  exact (continuous_apply i).mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    h (continuous_apply i))

theorem sweep_add (i : V) (hf : Continuous f) (hg : Continuous g) :
    sweep i (fun r => f r + g r) = fun r => sweep i f r + sweep i g r := by
  funext r
  have h := intervalIntegral.integral_add (μ := volume) (a := 0) (b := r i)
    (f := fun t => f (update r i t)) (g := fun t => g (update r i t))
    ((hf.comp (continuous_line i r)).intervalIntegrable _ _)
    ((hg.comp (continuous_line i r)).intervalIntegrable _ _)
  simp only [sweep, h, mul_add]

theorem sweep_const_mul (i : V) (c : ℝ) (f : (V → ℝ) → ℝ) :
    sweep i (fun r => c * f r) = fun r => c * sweep i f r := by
  funext r
  rw [sweep, intervalIntegral.integral_const_mul, sweep]
  ring

theorem sweep_zero (i : V) : sweep i (fun _ => (0:ℝ)) = fun _ => 0 := by
  funext r
  simp [sweep]

theorem sweep_sum {ι : Type*} (i : V) (s : Finset ι) {f : ι → (V → ℝ) → ℝ}
    (hf : ∀ k, Continuous (f k)) :
    sweep i (fun r => ∑ k ∈ s, f k r) = fun r => ∑ k ∈ s, sweep i (f k) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sweep_zero i
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sweep_add i (hf a) (continuous_finsetSum _ fun k _ => hf k), ih]

theorem sweep_nonneg (i : V) (hf : ∀ r, 0 ≤ f r) (r : V → ℝ) : 0 ≤ sweep i f r := by
  rcases le_total 0 (r i) with h | h
  · exact mul_nonneg h (intervalIntegral.integral_nonneg h fun t _ => hf _)
  · rw [sweep, intervalIntegral.integral_symm, mul_neg, ← neg_mul]
    exact mul_nonneg (neg_nonneg.mpr h) (intervalIntegral.integral_nonneg h fun t _ => hf _)

private theorem abs_integral_le {h k : ℝ → ℝ} (hh : Continuous h) (hk : Continuous k) {x : ℝ}
    (hb : ∀ t, |t| ≤ |x| → |h t| ≤ k |t|) :
    |∫ t in (0:ℝ)..x, h t| ≤ ∫ t in (0:ℝ)..|x|, k t := by
  have key : ∀ (y : ℝ) (u : ℝ → ℝ), 0 ≤ y → Continuous u → (∀ t, 0 ≤ t → t ≤ y → |u t| ≤ k t) →
      |∫ t in (0:ℝ)..y, u t| ≤ ∫ t in (0:ℝ)..y, k t := fun y u hy hu hq =>
    (intervalIntegral.abs_integral_le_integral_abs hy).trans
      (intervalIntegral.integral_mono_on hy (hu.abs.intervalIntegrable _ _)
        (hk.intervalIntegrable _ _) fun t ht => hq t ht.1 ht.2)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    refine key x h hx hh fun t h0 h1 => ?_
    have := hb t (by rwa [abs_of_nonneg h0, abs_of_nonneg hx])
    rwa [abs_of_nonneg h0] at this
  · rw [abs_of_nonpos hx]
    have e : ∫ t in (0:ℝ)..x, h t = -∫ t in (0:ℝ)..(-x), h (-t) := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
    rw [e, abs_neg]
    refine key (-x) (fun t => h (-t)) (neg_nonneg.mpr hx) (hh.comp continuous_neg) fun t h0 h1 => ?_
    have := hb (-t) (by rwa [abs_neg, abs_of_nonneg h0, abs_of_nonpos hx])
    rwa [abs_neg, abs_of_nonneg h0] at this

variable [Fintype V]

/-- The sum of the amplitudes. -/
def size (r : V → ℝ) : ℝ := ∑ x, |r x|

theorem size_update (r : V → ℝ) (i : V) (t : ℝ) :
    size (update r i t) = |t| + (size r - |r i|) := by
  have h (q : V → ℝ) : size q = |q i| + ∑ x ∈ Finset.univ.erase i, |q x| :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [h (update r i t), h r, update_self]
  have : ∑ x ∈ Finset.univ.erase i, |update r i t x| = ∑ x ∈ Finset.univ.erase i, |r x| :=
    Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  ring

theorem sweep_le {R B c : ℝ} (hf : Continuous f) (hB : 0 ≤ B) (hc : 0 < c)
    (h : ∀ r : V → ℝ, (∀ x, |r x| ≤ R) → |f r| ≤ B * Real.exp (c * size r))
    (hr : ∀ x, |r x| ≤ R) : |sweep i f r| ≤ R * B / c * Real.exp (c * size r) := by
  let D := B * Real.exp (c * (size r - |r i|))
  have hD : 0 ≤ D := by positivity
  have h1 : |∫ t in (0:ℝ)..r i, f (update r i t)| ≤ ∫ t in (0:ℝ)..|r i|, D * Real.exp (c * t) := by
    refine abs_integral_le (hf.comp (continuous_line i r)) (by fun_prop) fun t ht => ?_
    have hu : ∀ x, |update r i t x| ≤ R := fun x => by
      by_cases hx : x = i
      · subst hx
        simpa using ht.trans (hr x)
      · simpa [hx] using hr x
    refine (h _ hu).trans_eq ?_
    rw [size_update, mul_add, Real.exp_add]
    ring
  have h2 : ∫ t in (0:ℝ)..|r i|, D * Real.exp (c * t) ≤ B / c * Real.exp (c * size r) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun s => Real.exp s) hc.ne', integral_exp,
      mul_zero, Real.exp_zero, smul_eq_mul]
    have e : Real.exp (c * size r) = Real.exp (c * (size r - |r i|)) * Real.exp (c * |r i|) := by
      rw [← Real.exp_add]
      ring_nf
    have : D * (c⁻¹ * (Real.exp (c * |r i|) - 1)) = B / c * Real.exp (c * size r) - D * c⁻¹ := by
      rw [e]
      ring
    rw [this]
    have : 0 ≤ D * c⁻¹ := by positivity
    linarith
  rw [sweep, abs_mul]
  have hR : 0 ≤ R := (abs_nonneg _).trans (hr i)
  calc |r i| * |∫ t in (0:ℝ)..r i, f (update r i t)| ≤ R * (B / c * Real.exp (c * size r)) :=
        mul_le_mul (hr i) (h1.trans h2) (abs_nonneg _) hR
    _ = _ := by ring

end Sweep

section Series

variable [Fintype V] {J : V → V → ℝ} {g : V → (V → ℝ) → ℝ}

theorem continuous_walk (hg : ∀ i, Continuous (g i)) (n : ℕ) (i : V) : Continuous (walk J g n i) := by
  induction n generalizing i with
  | zero => exact continuous_sweep i (hg i)
  | succ n ih =>
    exact continuous_sweep i (continuous_finsetSum _ fun x _ => continuous_const.mul (ih x))

/-- Geometric decay in the number of steps, locally uniformly in the amplitudes. -/
theorem exists_walk_le (hg : ∀ i, Continuous (g i)) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i : V) (r : V → ℝ), (∀ x, |r x| ≤ R) →
      |walk J g n i r| ≤ C * (1/2)^n := by
  let A := ∑ x, ∑ y, |J x y|
  have hA : 0 ≤ A := by positivity
  have hAi (i) : ∑ y, |J i y| ≤ A :=
    Finset.single_le_sum (f := fun x => ∑ y, |J x y|) (fun x _ => by positivity) (Finset.mem_univ i)
  let Q := max R 0
  let c := 2 * Q * A + 1
  have hc : 0 < c := by positivity
  have hK : IsCompact {r : V → ℝ | ∀ x, |r x| ≤ R} := by
    have : {r : V → ℝ | ∀ x, |r x| ≤ R} = Set.pi univ fun _ => Icc (-R) R := by
      ext r
      simp only [mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Icc, abs_le]
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  choose B hB using fun i => hK.exists_bound_of_continuousOn (hg i).continuousOn
  let B' := ∑ i, |B i|
  have hB' : 0 ≤ B' := by positivity
  have hs (r : V → ℝ) : 0 ≤ size r := by unfold size; positivity
  have hstep : ∀ (n : ℕ) (i : V) (r : V → ℝ), (∀ x, |r x| ≤ R) →
      |walk J g n i r| ≤ Q * B' / c * (1/2)^n * Real.exp (c * size r) := by
    intro n
    induction n with
    | zero =>
      intro i r hr
      have hRQ : ∀ x, |r x| ≤ Q := fun x => (hr x).trans (le_max_left _ _)
      have h1 : ∀ q : V → ℝ, (∀ x, |q x| ≤ R) → |g i q| ≤ B' * Real.exp (c * size q) := by
        intro q hq
        have h2 : |g i q| ≤ B' := ((hB i q hq).trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        exact h2.trans (le_mul_of_one_le_right hB' (Real.one_le_exp (mul_nonneg hc.le (hs q))))
      have := sweep_le (i := i) (hg i) hB' hc h1 hr
      rw [pow_zero, mul_one]
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      gcongr
      exact le_max_left _ _
    | succ n ih =>
      intro i r hr
      have hE : 0 ≤ Q * B' / c * (1/2)^n := by positivity
      have h1 : ∀ q : V → ℝ, (∀ x, |q x| ≤ R) → |∑ x, J i x * walk J g n x q| ≤
          (A * (Q * B' / c * (1/2)^n)) * Real.exp (c * size q) := by
        intro q hq
        calc |∑ x, J i x * walk J g n x q| ≤ ∑ x, |J i x * walk J g n x q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x, |J i x| * (Q * B' / c * (1/2)^n * Real.exp (c * size q)) :=
              Finset.sum_le_sum fun x _ => by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (ih x q hq) (abs_nonneg _)
          _ = (∑ x, |J i x|) * (Q * B' / c * (1/2)^n * Real.exp (c * size q)) := by
              rw [Finset.sum_mul]
          _ ≤ A * (Q * B' / c * (1/2)^n * Real.exp (c * size q)) :=
              mul_le_mul_of_nonneg_right (hAi i) (by positivity)
          _ = _ := by ring
      have h2 := sweep_le (i := i) (continuous_finsetSum _ fun x _ =>
        continuous_const.mul (continuous_walk (J := J) hg n x)) (by positivity) hc h1 hr
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have h3 : R * (A * (Q * B' / c * (1/2)^n)) / c ≤ Q * A / c * (Q * B' / c * (1/2)^n) := by
        have : R * (A * (Q * B' / c * (1/2)^n)) ≤ Q * (A * (Q * B' / c * (1/2)^n)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        calc _ ≤ Q * (A * (Q * B' / c * (1/2)^n)) / c := div_le_div_of_nonneg_right this hc.le
          _ = _ := by ring
      have h4 : Q * A / c ≤ 1/2 := by
        rw [div_le_iff₀ hc]
        change Q * A ≤ 1/2 * (2 * Q * A + 1)
        linarith
      refine h3.trans ((mul_le_mul_of_nonneg_right h4 hE).trans_eq ?_)
      rw [pow_succ]
      ring
  refine ⟨Q * B' / c * Real.exp (c * (Fintype.card V * Q)), by positivity, fun n i r hr => ?_⟩
  have hsz : size r ≤ Fintype.card V * Q := by
    unfold size
    refine (Finset.sum_le_card_nsmul _ _ Q fun x _ => (hr x).trans (le_max_left _ _)).trans_eq ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  refine (hstep n i r hr).trans ?_
  have : Real.exp (c * size r) ≤ Real.exp (c * (Fintype.card V * Q)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsz hc.le)
  calc _ ≤ Q * B' / c * (1/2)^n * Real.exp (c * (Fintype.card V * Q)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

omit [DecidableEq V] in
theorem exists_box (r : V → ℝ) : ∀ x, |r x| ≤ size r := fun x =>
  Finset.single_le_sum (f := fun x => |r x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem summable_walk (hg : ∀ i, Continuous (g i)) (i : V) (r : V → ℝ) :
    Summable fun n => walk J g n i r := by
  obtain ⟨C, -, hC⟩ := exists_walk_le (J := J) hg (size r)
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num :
    (1/2:ℝ) < 1)).mul_left C) fun n => hC n i r (exists_box r)

theorem continuous_path (hg : ∀ i, Continuous (g i)) (i : V) : Continuous (path J g i) := by
  rw [continuous_iff_continuousAt]
  intro r
  let R := size r + 1
  obtain ⟨C, -, hC⟩ := exists_walk_le (J := J) hg R
  let U := {q : V → ℝ | ∀ x, |q x| < R}
  have hU : IsOpen U := by
    have : U = Set.pi univ fun _ => Ioo (-R) R := by
      ext q
      simp [U, Set.mem_pi, abs_lt]
    rw [this]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hr : r ∈ U := fun x => (exists_box r x).trans_lt (lt_add_one _)
  exact (continuousOn_tsum (fun n => (continuous_walk (J := J) hg n i).continuousOn)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_left C)
      fun n q hq => hC n i q fun x => (hq x).le).continuousAt (hU.mem_nhds hr)

theorem path_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hg : ∀ i r, 0 ≤ g i r) (i : V) (r : V → ℝ) :
    0 ≤ path J g i r := by
  refine tsum_nonneg fun n => ?_
  induction n generalizing i r with
  | zero => exact sweep_nonneg i (hg i) r
  | succ n ih =>
    exact sweep_nonneg i (fun q => Finset.sum_nonneg fun x _ => mul_nonneg (hJ i x) (ih x q)) r

/-- The first step of an open path. -/
theorem path_eq (hg : ∀ i, Continuous (g i)) (i : V) :
    path J g i = sweep i fun r => g i r + ∑ x, J i x * path J g x r := by
  funext r
  have hw (n i) := continuous_walk (J := J) hg n i
  have hp (i) := continuous_path (J := J) hg i
  have hq : Continuous fun r => ∑ x, J i x * path J g x r :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (hp x)
  rw [sweep_add i (hg i) hq]
  rw [path, (summable_walk hg i r).tsum_eq_zero_add]
  change sweep i (g i) r + _ = sweep i (g i) r + _
  congr 1
  obtain ⟨C, hC0, hC⟩ := exists_walk_le (J := J) hg (size r)
  have hu (t : ℝ) (ht : |t| ≤ |r i|) : ∀ x, |update r i t x| ≤ size r := fun x => by
    by_cases hx : x = i
    · subst hx
      simpa using ht.trans (exists_box r x)
    · simpa [hx] using exists_box r x
  let F (n : ℕ) (t : ℝ) := ∑ x, J i x * walk J g n x (update r i t)
  have hF (n) : Continuous (F n) := continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((hw n x).comp (continuous_line i r))
  have hle (t : ℝ) (ht : t ∈ Set.uIoc 0 (r i)) : |t| ≤ |r i| := by
    rcases le_total 0 (r i) with h | h
    · rw [Set.uIoc_of_le h] at ht
      rw [abs_of_pos ht.1, abs_of_nonneg h]
      exact ht.2
    · rw [Set.uIoc_of_ge h] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos h]
      linarith [ht.1]
  have hb (n) (t : ℝ) (ht : t ∈ Set.uIoc 0 (r i)) :
      ‖F n t‖ ≤ (∑ x, |J i x|) * C * (1/2)^n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC n x _ (hu t (hle t ht))) (abs_nonneg _)
  have hgeo : Summable fun n : ℕ => (∑ x, |J i x|) * C * (1/2:ℝ)^n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := r i) (F := F) (f := fun t => ∑' n, F n t)
    (fun n _ => (∑ x, |J i x|) * C * (1/2)^n) (fun n => (hF n).aestronglyMeasurable)
    (fun n => .of_forall fun t ht => hb n t ht) (.of_forall fun _ _ => hgeo)
    intervalIntegrable_const (.of_forall fun t ht =>
      (Summable.of_norm_bounded hgeo fun n => hb n t ht).hasSum)
  have he : (fun n => walk J g (n+1) i r) = fun n => r i * ∫ t in (0:ℝ)..r i, F n t := rfl
  rw [he, tsum_mul_left, hs.tsum_eq, sweep]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Summable.tsum_finsetSum fun x _ => (summable_walk hg x _).mul_left _]
  exact Finset.sum_congr rfl fun x _ => tsum_mul_left

/-- The integral equation has only one continuous solution. -/
theorem path_unique (hg : ∀ i, Continuous (g i)) {f : V → (V → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i))
    (h : ∀ i, f i = sweep i fun r => g i r + ∑ x, J i x * f x r) (i : V) : f i = path J g i := by
  let d (i : V) (r : V → ℝ) := f i r - path J g i r
  have hp (i) := continuous_path (J := J) hg i
  have hd (i) : Continuous (d i) := (hf i).sub (hp i)
  have hJf {q : V → (V → ℝ) → ℝ} (hq : ∀ i, Continuous (q i)) (i : V) :
      Continuous fun r => ∑ x, J i x * q x r :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (hq x)
  have hd1 (i) : d i = sweep i fun r => ∑ x, J i x * d x r := by
    funext r
    have h1 := congrFun (h i) r
    have h2 := congrFun (path_eq (J := J) hg i) r
    rw [sweep_add i (hg i) (hJf hf i)] at h1
    rw [sweep_add i (hg i) (hJf hp i)] at h2
    have h3 : (fun r => ∑ x, J i x * f x r) =
        fun r => ∑ x, J i x * path J g x r + ∑ x, J i x * d x r := by
      funext r
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [d]; ring
    rw [h3, sweep_add i (hJf hp i) (hJf hd i)] at h1
    change f i r - path J g i r = _
    linarith only [h1, h2]
  have hdw (n : ℕ) : ∀ i, d i = walk J (fun i r => ∑ x, J i x * d x r) n i := by
    induction n with
    | zero => exact hd1
    | succ n ih =>
      intro i
      rw [hd1 i, walk]
      simp only [← ih]
  funext r
  obtain ⟨C, -, hC⟩ := exists_walk_le (J := J) (g := fun i r => ∑ x, J i x * d x r)
    (hJf hd) (size r)
  have hz : |d i r| ≤ 0 := by
    have ht : Filter.Tendsto (fun n : ℕ => C * (1/2:ℝ)^n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1/2:ℝ) < 1)).const_mul C
    refine ge_of_tendsto' ht fun n => ?_
    rw [hdw n i]
    exact hC n i r (exists_box r)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

end Series

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
