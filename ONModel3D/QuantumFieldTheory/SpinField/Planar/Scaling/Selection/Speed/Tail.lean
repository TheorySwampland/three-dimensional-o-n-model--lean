module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Order.SuccPred.IntervalSucc

/-! A summable bound on fixed windows gives an integrable tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

open Filter MeasureTheory Set

variable {s₀ ℓ β : ℝ} {H : ℝ → ℝ}

/-- A summable bound on the successive windows controls the integral
on the whole half-line after some finite initial segment. -/
theorem integrable_of_window {u : ℕ → ℝ} {t₀ : ℝ} (hℓ : 0 < ℓ)
    (hm : AEMeasurable H (volume.restrict (Ioi t₀))) (hu : Summable u)
    (h : ∀ᶠ n in atTop, ∀ t ∈ Ioc (time s₀ ℓ n) (time s₀ ℓ n + ℓ), ‖H t‖ ≤ u n) :
    ∃ t₁, IntegrableOn H (Ioi t₁) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((tendsto_time s₀ hℓ).eventually_ge_atTop t₀).and h)
  let T (n : ℕ) := time s₀ ℓ (n + N)
  have hsucc (n : ℕ) : T (n + 1) = T n + ℓ := by
    unfold T
    rw [Nat.add_right_comm n 1 N, time_succ]
  have hmono : Monotone T := monotone_nat_of_le_succ fun n => by
    rw [hsucc]
    exact le_add_of_nonneg_right hℓ.le
  have hunb : ¬BddAbove (range T) := by
    rintro ⟨B, hB⟩
    have ht : Tendsto T atTop atTop := (tendsto_time s₀ hℓ).comp (tendsto_add_atTop_nat N)
    obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop B).exists
    exact hn.not_ge (hB (mem_range_self n))
  let slab (n : ℕ) := Ioc (T n) (T (n + 1))
  have hu' (n : ℕ) (t : ℝ) (ht : t ∈ slab n) : ‖H t‖ ≤ u (n + N) :=
    (hN (n + N) (Nat.le_add_left _ _)).2 t ⟨ht.1, ht.2.trans_eq (hsucc n)⟩
  have hi (n : ℕ) : IntegrableOn H (slab n) := by
    have hs : slab n ⊆ Ioi t₀ := fun _ ht =>
      lt_of_le_of_lt (hN (n + N) (Nat.le_add_left _ _)).1 ht.1
    exact IntegrableOn.of_bound measure_Ioc_lt_top
      (hm.mono_measure (Measure.restrict_mono_set _ hs)).aestronglyMeasurable _
      (ae_restrict_of_forall_mem measurableSet_Ioc (hu' n))
  refine ⟨T ⊥, ?_⟩
  rw [← iUnion_Ioc_map_succ_eq_Ioi (f := T) (fun _ => hmono bot_le) hunb]
  refine integrableOn_iUnion_of_summable_integral_norm hi ?_
  apply (((summable_nat_add_iff N).mpr hu).mul_right ℓ).of_norm_bounded
  intro n
  have hvol : volume.real (slab n) = ℓ := by
    unfold slab
    rw [Real.volume_real_Ioc, hsucc, add_sub_cancel_left, max_eq_left hℓ.le]
  rw [← hvol]
  exact norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun t ht => by
    rw [norm_norm]
    exact hu' n t ht

/-- After the discrete path has finite length, the original real-time
speed envelope has finite length on a tail as well. -/
theorem Envelope.integrable_of_summable (h : Envelope H ℓ) (hℓ : 0 < ℓ)
    (hs : Summable (cost H β s₀ ℓ)) : ∃ t₁, IntegrableOn H (Ioi t₁) := by
  obtain ⟨t₀, hi⟩ := h.square
  obtain ⟨K, hK, hcomp⟩ := h.compare
  have hm : AEMeasurable H (volume.restrict (Ioi t₀)) := by
    simpa only [Real.sqrt_sq (h.nonneg _)] using (Integrable.aemeasurable hi).sqrt
  apply integrable_of_window (s₀ := s₀) hℓ hm (hs.mul_left K)
  filter_upwards [(tendsto_time s₀ hℓ).eventually hcomp] with n hn t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg t)]
  exact (hn t ⟨ht.1.le, ht.2⟩).2.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (error_pos _ _).le) (zero_le_one.trans hK))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
