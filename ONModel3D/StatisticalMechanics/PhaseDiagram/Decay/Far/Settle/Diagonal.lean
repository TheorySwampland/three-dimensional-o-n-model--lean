module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Root
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Visit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Read

/-! Equal positive legs at one nonnegative source against equal negative legs at an arbitrary
real window, reconnect/trace.md (2) on the diagonal. The table of the order `n` is bounded by
the power `n` of the seminorm of the second order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle

open Filter MeasureTheory
open scoped Topology
open Duration (Window windowed two push push_nonneg tendsto_table)
open Product (table reading_exponential ray ray_causal admits_exchange labels)
open Ratio.Far (level level_eq)
open QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Tilt (reading)
open LayerBridge.Capacity (exchange continuous_exchange)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {p f : I → ℝ}

theorem table_le [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hp : 0 ≤ p) (f : I → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (hlt : 2 * table u v J i j {p} {f} ^ 2 - table u v J i j {p, p} {f, f} / 2 < s ^ 2)
    (n : ℕ) : |table u v J i j (.replicate n p) (.replicate n f)| ≤ (n.factorial : ℝ) ^ 2 * s ^ n := by
  have e := reading_exponential (u := u) (v := v) (J := J) (p := p) (f := f) hij
  have hz : table (N := N) u v J i j 0 0 = 1 := by
    have := LayerBridge.Capacity.mean_const (continuous_exchange (u := u) (v := v) (J := J) N) 1
    simpa [table, labels] using this
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp only [List.replicate, Multiset.replicate_zero, hz, pow_zero, Nat.factorial, Nat.cast_one,
    div_one, mul_one] at e0
  simp only [List.replicate, Multiset.replicate_one, pow_one, Nat.factorial, Nat.cast_one,
    div_one, neg_one_mul, mul_one] at e1
  simp only [List.replicate, Nat.factorial] at e2
  have hr (g : I → ℝ) : Multiset.replicate 2 g = {g, g} := rfl
  rw [hr, hr] at e2
  norm_num at e2
  have e3 : reading (exchange u v J) i [] (ray i j (-1) f) [ray i j 1 p, ray i j 1 p] =
      table u v J i j {p, p} {f, f} / 2 := e2
  have h := reading_le (v := ray i j (-1) f) (admits_exchange i u v hJ) (by simp [ray])
    (ray_causal hij hp (s := 1) (by simp)) hs (by rw [e0]; exact one_ne_zero)
    (by rw [e0, e1, e3]; linarith) n
  rw [e0, e n, abs_one, one_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, div_le_iff₀ (by positivity)] at h
  linarith

variable {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The diagonal bound in the infinite volume. -/
theorem windowed_diagonal (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {p : Window} (hp : 0 ≤ p)
    (f : Window) {s : ℝ} (hs : 0 ≤ s) (hl : level i j ν p f ≤ s ^ 2) (n : ℕ) :
    |windowed i j ν (.replicate n p) (.replicate n f)| ≤ (n.factorial : ℝ) ^ 2 * s ^ n := by
  have key (t : ℝ) (ht : s < t) :
      |windowed i j ν (.replicate n p) (.replicate n f)| ≤ (n.factorial : ℝ) ^ 2 * t ^ n := by
    have ht0 : 0 ≤ t := hs.trans ht.le
    have h1 := tendsto_table (i := i) (j := j) h {p} {f}
    have h2 := tendsto_table (i := i) (j := j) h {p, p} {f, f}
    have hlt : 2 * windowed i j ν {p} {f} ^ 2 - windowed i j ν {p, p} {f, f} / 2 < t ^ 2 := by
      have h3 := level_eq (i := i) (j := j) (ν := ν) p f
      have h4 : two i j ν p f = windowed i j ν {p} {f} := rfl
      rw [h4] at h3
      rw [← h3]
      exact hl.trans_lt (pow_lt_pow_left₀ ht hs two_ne_zero)
    have h3 := ((h1.pow 2).const_mul 2 |>.sub (h2.div_const 2)).eventually (gt_mem_nhds hlt)
    have h4 := tendsto_table (i := i) (j := j) h (.replicate n p) (.replicate n f)
    refine le_of_tendsto h4.abs (h3.mono fun k hk => ?_)
    rw [Multiset.map_replicate, Multiset.map_replicate]
    exact table_le hij (fun _ => h.pos.le) (push_nonneg _ hp) _ ht0 (by simpa using hk) n
  have hc : Tendsto (fun t : ℝ => (n.factorial : ℝ) ^ 2 * t ^ n) (𝓝[>] s)
      (𝓝 ((n.factorial : ℝ) ^ 2 * s ^ n)) :=
    ((continuous_const.mul (continuous_id.pow n)).tendsto s).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun t ht => key t ht)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle
end
