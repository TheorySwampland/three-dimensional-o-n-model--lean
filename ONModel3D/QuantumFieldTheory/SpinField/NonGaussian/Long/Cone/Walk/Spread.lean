module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Project
import Mathlib.Tactic.FieldSimp

/-! The walk must leave a ball after a time comparable to its potential. Spherical symmetry gives a fixed part of this mass to every prescribed direction. If the common mass of the steps is lost before that time, the killing alone gives the same persistence bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {S : Set Space} {x e : Space} {l M : ℝ} {n : ℕ}

theorem outside_subset (hl : 0 < l) : (ball (0:Space) (6*l))ᶜ ⊆ ⋃ i : Fin 3,
    ({y | 3*l ≤ height (EuclideanSpace.single i 1) y} ∪
      {y | 3*l ≤ height (-EuclideanSpace.single i 1) y}) := by
  intro y hy
  by_contra hh
  simp only [mem_iUnion,mem_union,mem_ofPred_eq,not_exists,not_or,not_le] at hh
  have hi (i : Fin 3) : y i ^ 2 ≤ (3*l)^2 := by
    have h := hh i
    simp only [height,inner_neg_left,EuclideanSpace.inner_single_left,map_one,one_mul] at h
    exact sq_le_sq' (by linarith only [h.2]) h.1.le
  apply hy
  rw [mem_ball_zero_iff]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  nlinarith only [hi 0,hi 1,hi 2,mul_pos hl hl]

theorem occupy_mass (hk : Measurable k) (n : ℕ) :
    occupy k univ x n univ = (∫⁻ y, k y) ^ n := by
  induction n with
  | zero => simp [occupy]
  | succ n ih =>
    rw [← occupy_next hk .univ]
    simp only [indicator_univ,average_const hk,mul_one]
    rw [lintegral_const,ih,pow_succ']

theorem Step.outward [SigmaFinite (shadow k e)] (h : Step U k c) (hl : 0 < l) (he : ‖e‖ = 1)
    (n : ℕ) : occupy k univ 0 n (ball 0 (6*l))ᶜ ≤ 6 * path (shadow k e) n {z | 3*l ≤ pos z n} := by
  refine (measure_mono (outside_subset hl)).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hh (d : Space) (hd : ‖d‖ = 1) :
      occupy k univ 0 n {y | 3*l ≤ height d y} = path (shadow k e) n {z | 3*l ≤ pos z n} := by
    have := h.shadow_finite d
    rw [h.crossed n]
    simp only [h.shadow_turn (hd.trans he.symm)]
  have hs (i : Fin 3) : ‖(EuclideanSpace.single i 1 : Space)‖ = 1 := by simp
  refine (Finset.sum_le_sum fun i _ => (measure_union_le _ _).trans_eq
    (congrArg₂ (· + ·) (hh _ (hs i)) (hh _ ((norm_neg _).trans (hs i))))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← two_mul,← mul_assoc]
  norm_num

theorem Step.escape (h : Step U k c) (hU : Decreasing U) (hl : 0 < l) (hM : 0 ≤ M)
    (hm : c * mass U l ≤ ENNReal.ofReal M) :
    ∃ m : ℕ, (m:ℝ) ≤ 144*M+1 ∧ occupy k univ 0 m (ball 0 (6*l)) ≤ ENNReal.ofReal (1/4) := by
  let N := ⌊144*M⌋₊+1
  by_contra! hh
  have hv := h.free_visits hU (x := 0) (t := 6*l) N
  have hN : 144*M < N := by
    unfold N
    push_cast
    exact Nat.lt_floor_add_one _
  have hu : c * mass U (6*l) ≤ ENNReal.ofReal (36*M) := by
    refine (mul_le_mul_right (hU.grow hl (by norm_num)) c).trans ?_
    rw [mul_left_comm,ENNReal.ofReal_mul (by norm_num)]
    norm_num
    gcongr
  have hs : (N:ℝ≥0∞) * ENNReal.ofReal (1/4) ≤
      ∑ i ∈ Finset.range N, occupy k univ 0 (i+1) (ball 0 (6*l)) := by
    rw [← nsmul_eq_mul,← Finset.card_range N,← Finset.sum_const,Finset.card_range]
    refine Finset.sum_le_sum fun i hi => (hh (i+1) ?_).le
    have hi' : i ≤ ⌊144*M⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have := (Nat.cast_le (α := ℝ).mpr hi').trans (Nat.floor_le (by positivity))
    push_cast
    linarith only [this]
  have ht := hs.trans (hv.trans hu)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul N.cast_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  linarith only [ht,hN]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
