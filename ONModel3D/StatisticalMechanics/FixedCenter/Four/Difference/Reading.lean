module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed readings with arbitrary bounded profile-dependent weights.
The entropy hypothesis is only used at one explicit test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph N V E) {s t B K D : ℝ} {l : Profile N V E → Side E → ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem amp_nonneg (q : Base N V E) : 0 ≤ G.amp q true := fun _ => norm_nonneg _

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem pos_of_box {ω : Snapshot N V E}
    (ht : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2) :
    Leaf.Pos (G.T ω.1 s ω.2 true) :=
  fun i => lt_of_lt_of_le (by norm_num) (ht i).1

theorem signal_bound {ω : Snapshot N V E} (hs : 0 < s) (hK : 0 ≤ K)
    (hq : Flow.Bounded K ω.1) (ht : ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (k : Bool) (i : Side E) : |signal G s k ω i| ≤ 4 * (K + s⁻¹) := by
  rw [signal, amp_record]
  have hT := pos_of_box G ht
  refine (Shift.signal_bound _ _ (amp_nonneg G ω.1) hs hT k _ i).trans ?_
  cases k
  · change 2 * (G.T ω.1 s ω.2 true i / s) ≤ _
    rw [div_eq_mul_inv]
    linarith only [hK,mul_le_mul_of_nonneg_right (ht i).2 (inv_pos.mpr hs).le]
  · change 2 * (G.amp ω.1 true i * G.T ω.1 s ω.2 true i) ≤ _
    linarith only [mul_le_mul (hq.amp G true i) (ht i).2 (hT i).le hK, inv_pos.mpr hs]

variable {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν]

theorem integrable_signal (hs : 0 < s) (hK : 0 ≤ K)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
    (hT : ∀ᵐ ω ∂ν, ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (k : Bool) (i : Side E) : Integrable (fun ω => signal G s k ω i) ν := by
  refine (integrable_const (4 * (K+s⁻¹))).mono' (measurable_signal G s k i).aestronglyMeasurable ?_
  filter_upwards [hq,hT] with ω hq' ht
  exact signal_bound G hs hK hq' ht k i

theorem integrable_reading (hs : 0 < s) (hK : 0 ≤ K)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
    (hT : ∀ᵐ ω ∂ν, ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (k : Bool) (hl : Measurable l) (hb : ∀ p i, |l p i| ≤ D) :
    Integrable (reading G s k l) ν :=
  integrable_finsetSum _ fun i _ =>
    (integrable_signal G hs hK hq hT k i).bdd_mul
      (((measurable_pi_apply i).comp (hl.comp (View.continuous_record G s).measurable)).aestronglyMeasurable)
      (ae_of_all _ fun _ => hb _ i)

private theorem scale_arith {F n : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : 0 < D)
    (h : t * √s * (F / D) ≤ 3 * (B*t^2) + 64*n * (t*√s)^2 / s) :
    F ≤ D * (3*B + 64*n) * t / √s := by
  apply le_of_mul_le_mul_left _ (mul_pos ht (Real.sqrt_pos.mpr hs))
  apply (div_le_div_iff_of_pos_right hd).mp
  rw [mul_div_assoc]
  refine h.trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hs.le]
  field_simp

theorem unit_le (he : Shift.Entropy ν (G.snap s) (B*t^2)) (hs : 0 < s)
    (ht : 0 < t) (hy : t * √s < 1/4) (hK : 0 ≤ K)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
    (hT : ∀ᵐ ω ∂ν, ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (k : Bool) (hl : Measurable l) (hb : ∀ p i, |l p i| ≤ 1) :
    t * √s * (∫ ω, reading G s k l ω ∂ν) ≤
      3 * (B*t^2) + 64 * (Fintype.card (Side E) : ℝ) * (t*√s)^2 / s := by
  have hy0 := mul_pos ht (Real.sqrt_pos.mpr hs)
  exact Shift.tested (ν := ν) (μ := G.snap s) (Z := reading G s k l)
    (T := fun ω : Snapshot N V E => G.T ω.1 s ω.2 true) he hs hy0 hy hT
    (integrable_reading G hs hK hq hT k hl hb)
    (moment G hs hy0 hy k hl (fun p _ => hb p))

theorem reading_le (he : Shift.Entropy ν (G.snap s) (B*t^2)) (hs : 0 < s)
    (ht : 0 < t) (hy : t * √s < 1/4) (hK : 0 ≤ K)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
    (hT : ∀ᵐ ω ∂ν, ∀ i, G.T ω.1 s ω.2 true i ∈ Set.Icc (1/2:ℝ) 2)
    (k : Bool) (hD : 0 < D) (hl : Measurable l) (hb : ∀ p i, |l p i| ≤ D) :
    (∫ ω, reading G s k l ω ∂ν) ≤ D * (3*B + 64 * (Fintype.card (Side E) : ℝ)) * t / √s := by
  let L (p : Profile N V E) (i : Side E) := l p i / D
  have hm : Measurable L := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp hl).div_const _
  have hd (p i) : |L p i| ≤ 1 := by
    unfold L
    rw [abs_div, abs_of_pos hD, div_le_one hD]
    exact hb _ _
  have h1 := unit_le G he hs ht hy hK hq hT k hm hd
  have hu : reading G s k L = fun ω => reading G s k l ω / D := by
    funext ω
    simp only [reading, L, Finset.sum_div, div_mul_eq_mul_div]
  rw [hu, integral_div] at h1
  exact scale_arith hs ht hD h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference
end
