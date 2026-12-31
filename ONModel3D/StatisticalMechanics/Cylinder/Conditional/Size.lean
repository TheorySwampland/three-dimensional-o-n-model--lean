module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Second
import Mathlib.Tactic

/-! The derivative of a score reads a single neighborhood, and its
size is paid by the interaction row. For the extensive square the
second explicit rotation costs a diagonal term and a volume average. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (axis action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

theorem dScore_reading (hb : 0 ≤ β) (hh : |h| ≤ 1) (p : Site →+ T)
    (c : Fin N) (i j : T) :
    Reading (dScore β p h c i j) (near p j) (diag i j * scale β + edge β p j i) := by
  refine ⟨fun ε => ?_,fun σ => ⟨fun ε => ?_,fun ε δ hδ => ?_⟩⟩
  · have hs := continuous_source (N := N) β p h j ε
    unfold dScore axis
    fun_prop
  · have he := edge_nonneg hb p j i
    have hd := diag_le i j
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg hd,abs_mul,bit_abs,one_mul]
      exact mul_le_mul (mul_le_of_le_one_right hd (spin_le (σ j) 0)) (source_le hb hh p j σ ε)
        (abs_nonneg _) hd
    rw [abs_mul,abs_neg,abs_mul,bit_abs,one_mul,abs_neg,abs_mul,abs_of_nonneg he,abs_mul,
      bit_abs,one_mul]
    exact (mul_le_of_le_one_left (by positivity) (spin_le (σ j) c)).trans
      (mul_le_of_le_one_right he (spin_le (σ i) c))
  · have hs := ((source_reading N hb hh p j).valid σ).read ε δ hδ
    have hj : bit j ε = bit j δ := congrArg FixedCenter.Large.Sign.unit (hδ j (near_self p j))
    rw [dScore,dScore,hs,hj]
    by_cases hi : i ∈ near p j
    · rw [show bit i ε = bit i δ from congrArg FixedCenter.Large.Sign.unit (hδ i hi)]
    rw [edge_zero β hi,zero_mul,zero_mul]

omit [AddCommGroup T] in
theorem dDrift_le [Nonempty T] (c : Fin N) (i j : T) (σ : T → Spin N) (ε : T → ℤˣ) :
    |dDrift c i j σ ε| ≤ 4 * diag i j + 4 / Fintype.card T := by
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  have hd := diag_le i j
  have hvj : |axis σ j| ≤ 1 := spin_le (σ j) 0
  have hvi : |axis σ i| ≤ 1 := spin_le (σ i) 0
  have left : |-(diag i j * (σ j).val c) * along c σ + axis σ j * axis σ i| ≤
      diag i j * Fintype.card T + 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg hd]
      exact mul_le_mul (mul_le_of_le_one_right hd (spin_le _ _)) (along_le _ _) (abs_nonneg _) hd
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hvi).trans hvj
  have right : |(diag i j * axis σ j) * (bit j ε * total σ ε) +
      (σ j).val c * (bit j ε * -(bit i ε * (σ i).val c))| ≤ diag i j * Fintype.card T + 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_of_nonneg hd,abs_mul,bit_abs,one_mul]
      exact mul_le_mul (mul_le_of_le_one_right hd hvj) (total_le _ _) (abs_nonneg _) hd
    rw [abs_mul,abs_mul,bit_abs,one_mul,abs_neg,abs_mul,bit_abs,one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (spin_le _ _)).trans (spin_le _ _)
  rw [dDrift,abs_div,abs_of_pos hv,div_le_iff₀ hv,abs_mul,abs_two,add_mul,div_mul_cancel₀ _ hv.ne']
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add left right))
    zero_le_two).trans_eq (by ring)

theorem Budget.bound_dScore (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β) (hh : |h| ≤ 1)
    (c : Fin N) (i j : T) :
    Bound μ (fun σ => cov (action β p h) σ (sample σ) (dScore β p h c i j σ))
      (4 * (diag i j * scale β + edge β p j i) * (49*K)) :=
  ha.sample_near hb (dScore_reading hb hh p c i j)
    (add_nonneg (mul_nonneg (diag_le i j) (scale_nonneg hb)) (edge_nonneg hb p j i))

theorem bound_dDrift (μ : Measure (T → Spin N)) [IsProbabilityMeasure μ]
    (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i j : T) :
    Bound μ (fun σ => mean (action β p h) σ (dDrift c i j σ))
      (4 * diag i j + 4 / Fintype.card T) := by
  have hd := diag_le i j
  refine Bound.of_abs μ (continuous_mean Sign.continuous_action fun ε => ?_) (by positivity)
    (fun σ => mean_abs _ σ (dDrift_le c i j σ))
  have hu := continuous_along (I := T) c
  have hv := continuous_total (N := N) ε
  unfold dDrift axis
  fun_prop

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
