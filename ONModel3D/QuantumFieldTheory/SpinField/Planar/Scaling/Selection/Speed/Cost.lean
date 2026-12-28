module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic.Linarith

/-! Sampling a square-integrable speed envelope on a logarithmic mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Filter MeasureTheory Set
open scoped Topology

/-- Logarithm of the inverse lattice spacing. -/
def time (s₀ ℓ : ℝ) (n : ℕ) : ℝ := s₀ + ℓ * n

/-- A summable allowance for the smoothing error. -/
def error (β s : ℝ) : ℝ := Real.exp (-(s ^ β))

/-- Step cost at the initial endpoint. -/
def cost (H : ℝ → ℝ) (β s₀ ℓ : ℝ) (n : ℕ) : ℝ :=
  H (time s₀ ℓ n) + error β (time s₀ ℓ n)

/-- Square integrability and comparison on windows of one mesh step
are required only on a tail of the real axis. -/
structure Envelope (H : ℝ → ℝ) (ℓ : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ H t
  square : ∃ t₀, IntegrableOn (fun t => H t ^ 2) (Ioi t₀)
  compare : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ s in atTop, ∀ t ∈ Icc s (s + ℓ),
    H s ≤ K * H t ∧ H t ≤ K * H s

variable {s₀ ℓ β δ : ℝ} {H : ℝ → ℝ}

theorem time_succ (s₀ ℓ : ℝ) (n : ℕ) : time s₀ ℓ (n + 1) = time s₀ ℓ n + ℓ := by
  simp [time, mul_add, add_assoc]

theorem tendsto_time (s₀ : ℝ) (hℓ : 0 < ℓ) : Tendsto (time s₀ ℓ) atTop atTop :=
  tendsto_atTop_add_const_left atTop s₀ (tendsto_natCast_atTop_atTop.const_mul_atTop hℓ)

theorem error_pos (β s : ℝ) : 0 < error β s := Real.exp_pos _

theorem error_le_one {s : ℝ} (hs : 0 ≤ s) (β : ℝ) : error β s ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hs β))

theorem error_antitone (hβ : 0 < β) : AntitoneOn (error β) (Ici 0) :=
  fun _ hx _ _ hxy => Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow hx hxy hβ.le))

/-- Every positive power of the allowance is summable. The starting
time can be arbitrary, since only late mesh points enter the comparison. -/
theorem summable_error (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β) (hδ : 0 < δ) :
    Summable (fun n => error β (time s₀ ℓ n) ^ δ) := by
  let c := δ * (ℓ / 2) ^ β
  have hc : 0 < c := mul_pos hδ (Real.rpow_pos_of_pos (half_pos hℓ) _)
  have hanti : AntitoneOn (fun t : ℝ => Real.exp (-c * t ^ β)) (Ici 0) :=
    fun _ hx _ _ hxy => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow hx hxy hβ.le) (neg_nonpos.mpr hc.le))
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-c * t ^ β)) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow neg_one_lt_zero hβ hc
  apply (hanti.summable_of_integrableOn_Ioi_zero hi
    (fun _ _ => (Real.exp_pos _).le)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(tendsto_time s₀ (half_pos hℓ)).eventually_ge_atTop 0] with n hn
  have hle : ℓ / 2 * n ≤ time s₀ ℓ n := by
    unfold time at hn ⊢
    linarith only [hn]
  rw [error, ← Real.exp_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp,
    neg_mul, neg_mul, neg_le_neg_iff, mul_comm (_ ^ β) δ]
  unfold c
  rw [mul_assoc, ← Real.mul_rpow (half_pos hℓ).le (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg (half_pos hℓ).le (Nat.cast_nonneg _)) hle hβ.le) hδ.le

/-- Integrate the lower comparison over disjoint windows to bound the
sum of the sampled squares by a fixed multiple of the tail integral. -/
theorem Envelope.summable_square (h : Envelope H ℓ) (s₀ : ℝ) (hℓ : 0 < ℓ) :
    Summable (fun n => H (time s₀ ℓ n) ^ 2) := by
  obtain ⟨t₀, hi⟩ := h.square
  obtain ⟨K, _, hK⟩ := h.compare
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_time s₀ hℓ).eventually ((eventually_ge_atTop t₀).and hK))
  let T (n : ℕ) := time s₀ ℓ (n + N)
  have hsucc (n : ℕ) : T (n + 1) = T n + ℓ := by
    unfold T
    rw [Nat.add_right_comm n 1 N, time_succ]
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact le_add_of_nonneg_right hℓ.le
  let slab (n : ℕ) := Ioc (T n) (T (n + 1))
  have hint : IntegrableOn (fun t => H t ^ 2) (⋃ n, slab n) := by
    refine hi.mono_set (iUnion_subset fun n _ ht => ?_)
    exact lt_of_le_of_lt (hN (n + N) (Nat.le_add_left _ _)).1 ht.1
  have hs := (hasSum_integral_iUnion (s := slab) (fun _ => measurableSet_Ioc)
    hmono.pairwise_disjoint_on_Ioc_succ hint).summable
  apply (summable_nat_add_iff N).mp
  refine ((hs.mul_left (K ^ 2)).div_const ℓ).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
  change H (T n) ^ 2 ≤ K ^ 2 * (∫ t in slab n, H t ^ 2) / ℓ
  rw [le_div_iff₀' hℓ, ← integral_const_mul]
  have hvol : volume.real (slab n) = ℓ := by
    unfold slab
    rw [Real.volume_real_Ioc, hsucc, add_sub_cancel_left, max_eq_left hℓ.le]
  rw [← hvol, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
    (Integrable.const_mul (hint.mono_set (subset_iUnion slab n)) _) measurableSet_Ioc ?_
  intro t ht
  have hle := (hN (n + N) (Nat.le_add_left _ _)).2 t
    ⟨ht.1.le, ht.2.trans_eq (hsucc n)⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (h.nonneg _) hle.1 _

theorem Envelope.cost_nonneg (h : Envelope H ℓ) (β s₀ : ℝ) (n : ℕ) :
    0 ≤ cost H β s₀ ℓ n :=
  add_nonneg (h.nonneg _) (error_pos _ _).le

theorem Envelope.summable_cost_sq (h : Envelope H ℓ) (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β) :
    Summable (fun n => cost H β s₀ ℓ n ^ 2) := by
  have he := summable_error s₀ hℓ hβ two_pos
  simp only [Real.rpow_two] at he
  exact (((h.summable_square s₀ hℓ).add he).mul_left 2).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun _ => add_sq_le)

theorem Envelope.tendsto_cost (h : Envelope H ℓ) (s₀ : ℝ) (hℓ : 0 < ℓ) (hβ : 0 < β) :
    Tendsto (cost H β s₀ ℓ) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero, Real.sqrt_sq (h.cost_nonneg β s₀ _)] using
    (h.summable_cost_sq s₀ hℓ hβ).tendsto_atTop_zero.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
