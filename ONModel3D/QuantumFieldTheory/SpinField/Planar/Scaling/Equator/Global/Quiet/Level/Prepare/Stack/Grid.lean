module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Equal angular divisions of a half turn. The Riemann sums of a
continuous family of Banach-space readings converge uniformly on a
compact parameter space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack

open Filter MeasureTheory Set Real
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N i : ℕ}

/-- The left endpoint of a cell in the angle grid. -/
def node (N i : ℕ) : ℝ := π/N * i

/-- Riemann sum on the angle grid. -/
def quad (N : ℕ) (f : ℝ → E) : E :=
  (π/N) • ∑ i ∈ Finset.range N, f (node N i)

theorem node_zero (N : ℕ) : node N 0 = 0 := by simp [node]

theorem node_last (hN : 0 < N) : node N N = π :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')

theorem node_step (N i : ℕ) : node N (i+1) - node N i = π/N := by
  simp only [node,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_sub_cancel_left]

theorem node_mono (N : ℕ) : Monotone (node N) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by positivity)

theorem node_mem (hN : 0 < N) (hi : i ≤ N) : node N i ∈ Icc 0 π :=
  ⟨by unfold node; positivity,((node_mono N) hi).trans_eq (node_last hN)⟩

theorem node_lt (hi : i < N) : node N i < π := by
  have hn : 0 < N := (Nat.zero_le i).trans_lt hi
  exact (mul_lt_mul_of_pos_left (Nat.cast_lt (α := ℝ) |>.mpr hi) (by positivity : 0 < π/N)).trans_eq
    (node_last hn)

private theorem cell_error {f : ℝ → E} (hf : Continuous f) {ε : ℝ}
    (h : ∀ t ∈ Ioc (node N i) (node N (i+1)), dist (f (node N i)) (f t) ≤ ε) :
    ‖(π/N) • f (node N i) - ∫ t in node N i..node N (i+1), f t‖ ≤ ε * (π/N) := by
  have hn := node_mono N (Nat.le_succ i)
  have he : (π/N) • f (node N i) - (∫ t in node N i..node N (i+1), f t) =
      ∫ t in node N i..node N (i+1), (f (node N i) - f t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const,node_step]
  rw [he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · rw [uIoc_of_le hn]
    exact fun t ht => (dist_eq_norm _ _).symm.trans_le (h t ht)
  · rw [abs_of_nonneg (sub_nonneg.mpr hn),node_step]

theorem quad_error {f : ℝ → E} (hf : Continuous f) {ε : ℝ} (hN : 0 < N)
    (h : ∀ a ∈ Icc 0 π, ∀ b ∈ Icc 0 π, dist a b ≤ π/N → dist (f a) (f b) ≤ ε) :
    dist (quad N f) (∫ t in 0..π, f t) ≤ ε * π := by
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := node N) (n := N)
    (μ := volume) (fun _ _ => hf.intervalIntegrable _ _)
  rw [node_zero,node_last hN] at he
  rw [dist_eq_norm,quad,Finset.smul_sum,← he,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi => cell_error (N := N) (i := i)
    hf (ε := ε) (fun t ht => ?_))).trans_eq ?_)
  · have ha := node_mem hN (Finset.mem_range.mp hi).le
    have hb := node_mem hN (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    refine h _ ha _ ⟨ha.1.trans ht.1.le,ht.2.trans hb.2⟩ ?_
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    exact (sub_le_sub ht.2 (le_refl (node N i))).trans_eq (node_step N i)
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

theorem quad_uniform {K : Type*} [PseudoMetricSpace K] {s : Set K} (hs : IsCompact s)
    {F : ℝ → K → E} (hf : Continuous (fun p : ℝ × K => F p.1 p.2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ s,
      dist (quad N (fun t => F t x)) (∫ t in 0..π, F t x) ≤ ε := by
  have hc := ((isCompact_Icc (a := (0:ℝ)) (b := π)).prod hs).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc (ε/π) (by positivity)
  have hlim : Tendsto (fun N : ℕ => π/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hlim.eventually_lt_const hδ] with N hN hstep x hx
  have hh := hf.comp (show Continuous (fun t : ℝ => (t,x)) from continuous_id.prodMk continuous_const)
  refine (quad_error (f := fun t => F t x) hh (ε := ε/π) hN ?_).trans_eq
    (div_mul_cancel₀ _ pi_ne_zero)
  intro a ha b hb hab
  refine (hd (a,x) ⟨ha,hx⟩ (b,x) ⟨hb,hx⟩ ?_).le
  rw [Prod.dist_eq,dist_self]
  exact max_lt (hab.trans_lt hstep) hδ

theorem quad_tendsto {f : ℝ → E} (hf : Continuous f) :
    Tendsto (fun N => quad N f) atTop (𝓝 (∫ t in 0..π, f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [quad_uniform (F := fun t (_ : ℝ) => f t)
    (isCompact_singleton (x := (0:ℝ))) (hf.comp continuous_fst) (half_pos hε)] with N hN
  exact (hN _ (mem_singleton _)).trans_lt (half_lt_self hε)

omit [CompleteSpace E] in
theorem quad_le {f g : ℝ → E} {ε : ℝ} (hN : 0 < N)
    (h : ∀ θ ∈ Icc 0 π, ‖f θ - g θ‖ ≤ ε) : ‖quad N f - quad N g‖ ≤ ε * π := by
  rw [quad,quad,← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
    h _ (node_mem hN (Finset.mem_range.mp hi).le))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'),mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack
