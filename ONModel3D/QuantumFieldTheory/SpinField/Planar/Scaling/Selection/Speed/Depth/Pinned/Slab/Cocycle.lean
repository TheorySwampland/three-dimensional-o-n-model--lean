module

public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vectors which are added along the steps of a positive contraction up to
bounded errors. Every such family is close to the partial sums of one
vector. The pairings at all later steps are bounded below by the error
times the norm at the reference length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab

open Finset
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {x : H} {a b s h : ℕ} {E : ℝ}

/-- The first n steps. -/
def partialSum (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H := ∑ i ∈ range n, T^i

theorem partialSum_add (T : H →L[ℂ] H) (a b : ℕ) :
    partialSum T (a+b) = partialSum T a + T^a * partialSum T b := by
  rw [partialSum,sum_range_add,partialSum,partialSum,mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => pow_add T a i)

theorem partialSum_one_sub (T : H →L[ℂ] H) (n : ℕ) : partialSum T n * (1-T) = 1-T^n := by
  have h := geom_sum_mul_neg T n
  exact h

private theorem norm_add_of_nonneg {x y : H} (h : 0 ≤ (⟪x,y⟫_ℂ).re) : ‖x‖ ≤ ‖x+y‖ := by
  have he := norm_add_sq (𝕜 := ℂ) x y
  change _ = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at he
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith only [he,h,sq_nonneg ‖y‖])

theorem contraction_power (hn : ‖T‖ ≤ 1) (n : ℕ) (x : H) : ‖(T^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans ih)

variable [CompleteSpace H]

theorem move_power (hT : T.IsPositive) (n : ℕ) (x y : H) : ⟪(T^n) x,y⟫_ℂ = ⟪x,(T^n) y⟫_ℂ := by
  have h : star (T^n) = T^n := by rw [star_pow,hT.isSelfAdjoint.star_eq]
  have h' := ContinuousLinearMap.adjoint_inner_left (T^n) y x
  rw [← ContinuousLinearMap.star_eq_adjoint,h] at h'
  exact h'

theorem power_nonneg (hT : T.IsPositive) (n : ℕ) (x : H) : 0 ≤ (⟪x,(T^n) x⟫_ℂ).re := by
  rcases Nat.even_or_odd' n with ⟨k,rfl | rfl⟩
  · rw [two_mul,pow_add,mul_apply_eq_comp,← move_power hT k]
    exact inner_self_nonneg (𝕜 := ℂ)
  · rw [show 2*k+1 = k+(1+k) by omega,pow_add,mul_apply_eq_comp,← move_power hT k,pow_add,pow_one,
      mul_apply_eq_comp]
    exact hT.re_inner_nonneg_right _

theorem sum_nonneg (hT : T.IsPositive) (a b h : ℕ) (x : H) :
    0 ≤ (⟪partialSum T a x,(T^h) (partialSum T b x)⟫_ℂ).re := by
  simp only [partialSum,sum_apply,map_sum,sum_inner,inner_sum,Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [move_power hT,← mul_apply_eq_comp,← mul_apply_eq_comp,← pow_add,← pow_add]
  exact power_nonneg hT _ x

theorem partialSum_norm_mono (hT : T.IsPositive) (hab : a ≤ b) (x : H) :
    ‖partialSum T a x‖ ≤ ‖partialSum T b x‖ := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [partialSum_add]
  exact norm_add_of_nonneg (sum_nonneg hT a c a x)

/-- A shorter step moves a vector at most as far as a longer one. -/
theorem step_mono (hT : T.IsPositive) (hab : a ≤ b) (x : H) : ‖x-(T^a) x‖ ≤ ‖x-(T^b) x‖ := by
  have he (n : ℕ) : x-(T^n) x = partialSum T n ((1-T) x) := by
    rw [← mul_apply_eq_comp,partialSum_one_sub]
    rfl
  rw [he,he]
  exact partialSum_norm_mono hT hab _

/-- Partial sums start with the identity, so they are onto. -/
theorem solve (hT : T.IsPositive) (hs : 1 ≤ s) (y : H) : ∃ w, partialSum T s w = y := by
  have hu : IsUnit (partialSum T s) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := 1) zero_lt_one fun x => ?_
    have h₁ : ‖x‖^2 ≤ (⟪partialSum T s x,x⟫_ℂ).re := by
      simp only [partialSum,sum_apply,sum_inner,Complex.re_sum]
      have h₀ : ‖x‖^2 = (⟪(T^0) x,x⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
      rw [h₀]
      refine single_le_sum (f := fun i => (⟪(T^i) x,x⟫_ℂ).re) (fun i _ => ?_) (mem_range.mpr hs)
      rw [move_power hT]
      exact power_nonneg hT i x
    rw [NNReal.coe_one,mul_one]
    exact h₁.trans (Complex.re_le_norm _)
  obtain ⟨u,hu⟩ := hu
  refine ⟨(↑u⁻¹ : H →L[ℂ] H) y,?_⟩
  rw [← hu,← mul_apply_eq_comp,Units.mul_inv]
  rfl

/-- Up to four times the reference length the partial sums stay comparable. -/
theorem partialSum_norm_le (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (ha : a ≤ 4*s) (x : H) :
    ‖partialSum T a x‖ ≤ 4 * ‖partialSum T s x‖ := by
  refine (partialSum_norm_mono hT ha x).trans ?_
  have h (n : ℕ) : ‖partialSum T (s+n) x‖ ≤ ‖partialSum T s x‖ + ‖partialSum T n x‖ := by
    rw [partialSum_add]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (contraction_power hn s _))
  have h₁ := h (s+(s+s))
  have h₂ := h (s+s)
  have h₃ := h s
  rw [show 4*s = s+(s+(s+s)) by ring]
  linarith only [h₁,h₂,h₃]

variable {e v : ℕ → H}

/-- A family with bounded additive errors which vanishes at the reference
length is bounded. The average over a full period removes every other term. -/
theorem defect_le (hT : T.IsPositive) (hs : 1 ≤ s)
    (he : ∀ a b, a+b ≤ 4*s → ‖e (a+b) - e a - (T^a) (e b)‖ ≤ E) (hz : e s = 0) (ha : a ≤ 4*s) :
    ‖e a‖ ≤ 7*E := by
  have hE : 0 ≤ E := (norm_nonneg _).trans (he 0 0 (Nat.zero_le _))
  have wrap (l : ℕ) (hl : s+l ≤ 4*s) : ‖e (s+l) - e l‖ ≤ E := by
    have h := he l s (by omega)
    rwa [hz,map_zero,sub_zero,add_comm l s] at h
  have near (l : ℕ) (hl : l ≤ s) : ‖e l - (T^s) (e l)‖ ≤ 2*E := by
    have h₁ := wrap l (by omega)
    have h₂ := he s l (by omega)
    rw [hz,sub_zero] at h₂
    have h := norm_sub_le (e (s+l) - (T^s) (e l)) (e (s+l) - e l)
    rw [show e (s+l) - (T^s) (e l) - (e (s+l) - e l) = e l - (T^s) (e l) by abel] at h
    linarith only [h,h₁,h₂]
  have add (a b : ℕ) (ha : a ≤ s) (hb : b < s) : ‖e ((a+b) % s) - e a - e b‖ ≤ 4*E := by
    have h₁ := he a b (by omega)
    have h₂ := (step_mono hT ha (e b)).trans (near b hb.le)
    have h₃ : ‖e (a+b) - e a - e b‖ ≤ 3*E := by
      have h := norm_sub_le (e (a+b) - e a - (T^a) (e b)) (e b - (T^a) (e b))
      rw [show e (a+b) - e a - (T^a) (e b) - (e b - (T^a) (e b)) = e (a+b) - e a - e b by abel] at h
      linarith only [h,h₁,h₂]
    rcases lt_or_ge (a+b) s with h | h
    · rw [Nat.mod_eq_of_lt h]
      linarith only [h₃,hE]
    · obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h
      have hc' : c < s := by omega
      rw [hc,Nat.add_mod_left,Nat.mod_eq_of_lt hc']
      have h₄ := wrap c (by omega)
      rw [hc] at h₃
      have h := norm_sub_le (e (s+c) - e a - e b) (e (s+c) - e c)
      rw [show e (s+c) - e a - e b - (e (s+c) - e c) = e c - e a - e b by abel] at h
      linarith only [h,h₃,h₄]
  have small (a : ℕ) (ha : a ≤ s) : ‖e a‖ ≤ 4*E := by
    have : NeZero s := ⟨by omega⟩
    have hp : (∑ b : Fin s, e ((a+b.val) % s)) = ∑ b : Fin s, e b.val := by
      refine (sum_congr rfl fun b _ => ?_).trans (Equiv.sum_comp (Equiv.addLeft (Fin.ofNat s a)) fun b => e b.val)
      simp [Fin.val_add,Fin.ofNat,Nat.add_mod]
    have hq : (s:ℝ) * ‖e a‖ ≤ s * (4*E) := by
      have h₁ : ‖∑ b : Fin s, (e ((a+b.val) % s) - e a - e b.val)‖ ≤ ∑ _b : Fin s, 4*E :=
        norm_sum_le_of_le _ fun b _ => add a b.val ha b.isLt
      rw [sum_sub_distrib,sum_sub_distrib,hp,sum_const,card_univ,Fintype.card_fin,
        show (∑ b : Fin s, e b.val) - s • e a - ∑ b : Fin s, e b.val = -(s • e a) by abel,norm_neg,
        sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast] at h₁
      exact h₁
    exact le_of_mul_le_mul_left hq (Nat.cast_pos.mpr hs)
  have step (l : ℕ) (hl : s+l ≤ 4*s) {D : ℝ} (hD : ‖e l‖ ≤ D) : ‖e (s+l)‖ ≤ D+E := by
    have h₁ := wrap l hl
    have h := norm_add_le (e (s+l) - e l) (e l)
    rw [sub_add_cancel] at h
    linarith only [h,h₁,hD]
  rcases le_or_gt a s with h | h
  · exact (small a h).trans (by linarith only [hE])
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rcases le_or_gt b s with h | h
  · exact (step b ha (small b h)).trans (by linarith only [hE])
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rcases le_or_gt c s with h | h
  · exact (step _ ha (step c (by omega) (small c h))).trans (by linarith only [hE])
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h.le
  exact (step _ ha (step _ (by omega) (step d (by omega) (small d (by omega))))).trans (by linarith only [hE])

/-- The pairing of two lengths at any later step. -/
theorem pair_lower (hT : T.IsPositive) (hn : ‖T‖ ≤ 1) (hs : 1 ≤ s)
    (hv : ∀ a b, a+b ≤ 4*s → ‖v (a+b) - v a - (T^a) (v b)‖ ≤ E) (ha : a ≤ 4*s) (hb : b ≤ 4*s) (h : ℕ) :
    -(56 * E * (‖v s‖+E)) ≤ (⟪v a,(T^h) (v b)⟫_ℂ).re := by
  obtain ⟨w,hw⟩ := solve hT hs (v s)
  let e (n : ℕ) := v n - partialSum T n w
  have he (n : ℕ) (hn' : n ≤ 4*s) : ‖e n‖ ≤ 7*E := by
    refine defect_le (e := e) hT hs (fun a b hab => ?_) (by simp only [e,hw,sub_self]) hn'
    have hh : e (a+b) - e a - (T^a) (e b) = v (a+b) - v a - (T^a) (v b) := by
      simp only [e,partialSum_add,add_apply,mul_apply_eq_comp,map_sub]
      abel
    rw [hh]
    exact hv a b hab
  have hE : 0 ≤ E := (norm_nonneg _).trans (hv 0 0 (Nat.zero_le _))
  have hp : ‖partialSum T a w‖ ≤ 4 * ‖v s‖ := hw ▸ partialSum_norm_le hT hn ha w
  have hq : ‖v b‖ ≤ 4 * ‖v s‖ + 7*E := by
    have h₁ : ‖partialSum T b w‖ ≤ 4 * ‖v s‖ := hw ▸ partialSum_norm_le hT hn hb w
    have h₂ := norm_add_le (partialSum T b w) (e b)
    rw [show partialSum T b w + e b = v b by simp only [e]; abel] at h₂
    linarith only [h₁,h₂,he b hb]
  have hd : ⟪v a,(T^h) (v b)⟫_ℂ = ⟪partialSum T a w,(T^h) (partialSum T b w)⟫_ℂ +
      ⟪e a,(T^h) (v b)⟫_ℂ + ⟪partialSum T a w,(T^h) (e b)⟫_ℂ := by
    simp only [e,map_sub,inner_sub_left,inner_sub_right]
    ring
  have h₁ : |(⟪e a,(T^h) (v b)⟫_ℂ).re| ≤ 7*E * (4 * ‖v s‖ + 7*E) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul (he a ha)
      ((contraction_power hn h _).trans hq) (norm_nonneg _) (by positivity)))
  have h₂ : |(⟪partialSum T a w,(T^h) (e b)⟫_ℂ).re| ≤ 4 * ‖v s‖ * (7*E) :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul hp
      ((contraction_power hn h _).trans (he b hb)) (norm_nonneg _) (by positivity)))
  have h₃ := sum_nonneg hT a b h w
  rw [hd,Complex.add_re,Complex.add_re]
  have h₄ := (abs_le.mp h₁).1
  have h₅ := (abs_le.mp h₂).1
  nlinarith only [h₃,h₄,h₅,mul_nonneg hE hE]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Slab
