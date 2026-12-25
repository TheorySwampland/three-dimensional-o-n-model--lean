module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Continuity

/-! Weighted averages over the scales in summable/laplacian.md. The weights
vary slowly against the shifted energies and the first scales are negligible,
so shifts of the index and relatively small errors do not change a limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter
open scoped Topology

/-- The regularity of the energies of the scales. -/
structure Regular (E : ℕ → ℝ) : Prop where
  lower : ∀ j, ((4:ℝ)^j)⁻¹ ≤ E j
  bound : ∃ C, ∀ j, E j ≤ C
  step : ∃ C, 1 ≤ C ∧ ∀ j, E (j+1) ≤ C * E j

/-- Weights varying slowly against the energies. -/
structure Slow (E : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ n i, 0 ≤ P n i
  summable : ∀ n, Summable (P n)
  pos : ∀ n, 0 < ∑' i, P n i * E i
  slow : ∀ m : ℕ, Tendsto (fun n => (∑' i, |P n (i+1) - P n i| * E (i-m)) /
    ∑' i, P n i * E i) atTop (𝓝 0)
  first : Tendsto (fun n => (∑' i, P n i / 4^i) / ∑' i, P n i * E i) atTop (𝓝 0)

/-- The average of a sequence relative to the energy. -/
def ratio (E p a : ℕ → ℝ) : ℝ := (∑' i, p i * a i) / ∑' i, p i * E i

variable {E a b e : ℕ → ℝ} {P : ℕ → ℕ → ℝ} {C : ℝ} {m : ℕ}

theorem Regular.pos (h : Regular E) (j : ℕ) : 0 < E j :=
  lt_of_lt_of_le (by positivity) (h.lower j)

theorem Regular.abs_bound (h : Regular E) : ∃ C, 0 ≤ C ∧ ∀ j, |E j| ≤ C := by
  obtain ⟨C,hC⟩ := h.bound
  exact ⟨C, (h.pos 0).le.trans (hC 0), fun j => by rw [abs_of_pos (h.pos j)]; exact hC j⟩

theorem Regular.tame_bound (h : Regular E) (ha : ∀ i, |a i| ≤ C * E (i-m)) :
    ∃ M, 0 ≤ M ∧ ∀ i, |a i| ≤ M := by
  obtain ⟨B,hB,hE⟩ := h.abs_bound
  refine ⟨|C| * B, by positivity, fun i => (ha i).trans ?_⟩
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hE _)

theorem Slow.summable_mul (h : Slow E P) (n : ℕ) (ha : ∀ i, |a i| ≤ C) :
    Summable fun i => P n i * a i :=
  Summable.of_norm_bounded ((h.summable n).mul_right C) fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg n i)]
    exact mul_le_mul_of_nonneg_left (ha i) (h.nonneg n i)

theorem Slow.ratio_sub (h : Slow E P) (n : ℕ) (ha : ∀ i, |a i| ≤ C) {B : ℝ}
    (hb : ∀ i, |b i| ≤ B) :
    ratio E (P n) (fun i => a i - b i) = ratio E (P n) a - ratio E (P n) b := by
  simp only [ratio, mul_sub]
  rw [(h.summable_mul n ha).tsum_sub (h.summable_mul n hb), sub_div]

theorem ratio_mul_left (c : ℝ) (p : ℕ → ℝ) :
    ratio E p (fun i => c * a i) = c * ratio E p a := by
  simp only [ratio, mul_left_comm _ c, tsum_mul_left, mul_div_assoc]

theorem Slow.ratio_mono (h : Slow E P) (n : ℕ) (ha : ∀ i, |a i| ≤ C) {B : ℝ}
    (hb : ∀ i, |b i| ≤ B) (hab : ∀ i, a i ≤ b i) :
    ratio E (P n) a ≤ ratio E (P n) b := by
  unfold ratio
  exact div_le_div_of_nonneg_right ((h.summable_mul n ha).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (hab i) (h.nonneg n i)) (h.summable_mul n hb)) (h.pos n).le

theorem Slow.abs_ratio_le (h : Slow E P) (n : ℕ) {B : ℝ} (hb : ∀ i, |b i| ≤ B)
    (hab : ∀ i, |a i| ≤ b i) : |ratio E (P n) a| ≤ ratio E (P n) b := by
  have ha i : |a i| ≤ B := (hab i).trans ((le_abs_self _).trans (hb i))
  rw [abs_le]
  constructor
  · have := h.ratio_mono n (a := fun i => (-1) * b i) (C := B) (by simpa using hb) ha
      fun i => by linarith [neg_abs_le (a i), hab i]
    rw [ratio_mul_left] at this
    linarith
  · exact h.ratio_mono n ha hb fun i => (le_abs_self _).trans (hab i)

theorem Slow.ratio_first (h : Slow E P) :
    Tendsto (fun n => ratio E (P n) fun i => ((4:ℝ)^i)⁻¹) atTop (𝓝 0) := by
  simpa only [ratio, div_eq_mul_inv] using h.first

/-- A shift of the index changes the average by a small amount. -/
theorem Slow.shift (h : Slow E P) (hE : Regular E) (ha : ∀ i, |a i| ≤ C * E (i-m)) :
    Tendsto (fun n => ratio E (P n) fun i => a (i+1) - a i) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := hE.tame_bound ha
  obtain ⟨B,hB,hEB⟩ := hE.abs_bound
  obtain ⟨K,hK,hs⟩ := hE.step
  have hc i : |a (i+1)| ≤ |C| * K * E (i-m) := by
    refine (ha _).trans ?_
    have h1 : E (i+1-m) ≤ K * E (i-m) := by
      rcases Nat.lt_or_ge i m with hi | hi
      · rw [show i+1-m = 0 by omega, show i-m = 0 by omega]
        nlinarith [hE.pos 0]
      · rw [show i+1-m = i-m+1 by omega]; exact hs _
    calc C * E (i+1-m) ≤ |C| * E (i+1-m) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (hE.pos _).le
      _ ≤ |C| * (K * E (i-m)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      _ = _ := by ring
  have hlim := ((h.slow m).const_mul (|C| * K)).add (h.first.const_mul M)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hH := h.pos n
  have hd : Summable fun i => |P n (i+1) - P n i| :=
    (((summable_nat_add_iff 1).2 (h.summable n)).sub (h.summable n)).abs
  have hdE : Summable fun i => |P n (i+1) - P n i| * E (i-m) :=
    Summable.of_norm_bounded (hd.mul_right B) fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul_of_nonneg_left (hEB _) (abs_nonneg _)
  have h4 : Summable fun i => P n i / 4^i :=
    Summable.of_nonneg_of_le (fun i => div_nonneg (h.nonneg n i) (by positivity))
      (fun i => div_le_self (h.nonneg n i) (one_le_pow₀ (by norm_num))) (h.summable n)
  have h0 := h.summable_mul n hb
  have h1 : Summable fun i => P n i * a (i+1) := h.summable_mul n fun i => hb (i+1)
  have h2 : Summable fun i => P n (i+1) * a (i+1) := (summable_nat_add_iff 1).2 h0
  have hid : ∑' i, P n i * (a (i+1) - a i) =
      ∑' i, (P n i - P n (i+1)) * a (i+1) - P n 0 * a 0 := by
    simp only [mul_sub, sub_mul]
    rw [h1.tsum_sub h0, h1.tsum_sub h2, h0.tsum_eq_zero_add]
    ring
  have hle : |∑' i, P n i * (a (i+1) - a i)| ≤
      |C| * K * (∑' i, |P n (i+1) - P n i| * E (i-m)) + M * ∑' i, P n i / 4^i := by
    rw [hid]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [← tsum_mul_left, ← Real.norm_eq_abs]
      refine tsum_of_norm_bounded (hdE.mul_left _).hasSum fun i => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
      nlinarith [mul_le_mul_of_nonneg_left (hc i) (abs_nonneg (P n (i+1) - P n i))]
    · rw [abs_mul, abs_of_nonneg (h.nonneg n 0), mul_comm]
      refine mul_le_mul (hb 0) ?_ (h.nonneg n 0) hM
      simpa using h4.le_tsum 0 fun i _ => div_nonneg (h.nonneg n i) (by positivity)
  rw [ratio, Real.norm_eq_abs, abs_div, abs_of_pos hH, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hle hH.le

/-- The delayed energies have the same average. -/
theorem Slow.delay (h : Slow E P) (hE : Regular E) (m : ℕ) :
    Tendsto (fun n => ratio E (P n) fun i => E (i-m)) atTop (𝓝 1) := by
  obtain ⟨B,-,hB⟩ := hE.abs_bound
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    exact (div_self (h.pos n).ne').symm
  | succ m ih =>
    have hs := h.shift hE (a := fun i => E (i-(m+1))) (C := 1) (m := m+1) fun i => by
      rw [abs_of_pos (hE.pos _), one_mul]
    have := ih.sub hs
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [← h.ratio_sub n (fun i => hB (i-m)) (B := 2*B)
      fun i => (abs_sub _ _).trans (by linarith [hB (i+1-(m+1)), hB (i-(m+1))])]
    congr 1
    funext i
    rw [show i+1-(m+1) = i-m by omega]
    ring

/-- Errors that are small relative to the energy do not contribute. -/
theorem Slow.null (h : Slow E P) (hE : Regular E) (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ i, |a i| ≤ e i * E (i-m)) :
    Tendsto (fun n => ratio E (P n) a) atTop (𝓝 0) := by
  obtain ⟨B,hB0,hB⟩ := hE.abs_bound
  obtain ⟨K,hK⟩ := he.bddAbove_range
  have hK' i : e i ≤ |K| := (hK ⟨i,rfl⟩).trans (le_abs_self K)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.1 (he.eventually (ge_mem_nhds (show 0 < ε/4 by positivity)))
  have h1 := (h.delay hE m).eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num))
  have h2 := (h.ratio_first.const_mul (|K| * B * 4^k)).eventually
    (gt_mem_nhds (show |K| * B * 4^k * 0 < ε/2 by simpa using half_pos hε))
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨n₀, fun n hn' => ?_⟩
  obtain ⟨h1,h2⟩ := hn n hn'
  rw [Real.dist_eq, sub_zero]
  have hinv i : |((4:ℝ)^i)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hle i : |a i| ≤ ε/4 * E (i-m) - (-(|K| * B * 4^k)) * ((4:ℝ)^i)⁻¹ := by
    have hEp := hE.pos (i-m)
    have hEB := (le_abs_self _).trans (hB (i-m))
    have hp : 0 ≤ |K| * B * 4^k * ((4:ℝ)^i)⁻¹ := by positivity
    rcases le_or_gt k i with hi | hi
    · have := mul_le_mul_of_nonneg_right (hk i hi) hEp.le
      linarith [ha i]
    · have h3 : 1 ≤ (4:ℝ)^k * ((4:ℝ)^i)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hi.le
      have h4 : |a i| ≤ |K| * B := (ha i).trans
        ((mul_le_mul_of_nonneg_right (hK' i) hEp.le).trans
          (mul_le_mul_of_nonneg_left hEB (abs_nonneg K)))
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |K| * B by positivity)
      have h6 : 0 ≤ ε/4 * E (i-m) := by positivity
      linarith
  have hb1 i : |ε/4 * E (i-m)| ≤ ε/4 * B := by
    rw [abs_mul, abs_of_pos (show 0 < ε/4 by positivity)]; gcongr; exact hB _
  have hb2 i : |(-(|K| * B * 4^k)) * ((4:ℝ)^i)⁻¹| ≤ |K| * B * 4^k := by
    rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ |K| * B * 4^k by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hinv i)
  have := h.abs_ratio_le n (B := ε/4*B + |K| * B * 4^k)
    (fun i => (abs_sub _ _).trans (add_le_add (hb1 i) (hb2 i))) hle
  rw [h.ratio_sub n hb1 hb2, ratio_mul_left, ratio_mul_left] at this
  nlinarith

theorem Slow.bounded (h : Slow E P) (hE : Regular E) (hC : 0 ≤ C)
    (ha : ∀ i, |a i| ≤ C * E (i-m)) : ∀ᶠ n in atTop, |ratio E (P n) a| ≤ 2 * C := by
  obtain ⟨B,hB0,hB⟩ := hE.abs_bound
  filter_upwards [(h.delay hE m).eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n hn
  have := h.abs_ratio_le n (B := C * B) (fun i => by
    rw [abs_mul, abs_of_nonneg hC]; gcongr; exact hB _) ha
  rw [ratio_mul_left] at this
  nlinarith

/-- A tame sequence has a limit average along an ultrafilter. -/
theorem Slow.limit (h : Slow E P) (hE : Regular E) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (ha : ∀ i, |a i| ≤ C * E (i-m)) :
    ∃ l, Tendsto (fun n => ratio E (P n) a) U (𝓝 l) := by
  have hC : 0 ≤ C := by nlinarith [(abs_nonneg _).trans (ha 0), hE.pos (0-m)]
  obtain ⟨l,_,hl⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_Icc (a := -(2*C)) (b := 2*C)) (U.map fun n => ratio E (P n) a)
    (hU ((h.bounded hE hC ha).mono fun n hn => abs_le.1 hn))
  exact ⟨l,hl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
