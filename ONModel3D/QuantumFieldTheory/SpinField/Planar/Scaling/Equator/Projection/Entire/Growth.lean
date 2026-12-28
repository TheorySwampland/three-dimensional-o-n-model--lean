module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Word
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp

/-!
# Absolute ordered Taylor sums from a finite-table bound

One binomial coefficient controls a split into two blocks. Its
exponential cost is absorbed by increasing the constant in each
block. The exponent of the factorial stays below one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire

open Critical QFTInfra.WightmanAxiom Filter Complex
open scoped InnerProductSpace Topology

variable {P : Set RealTest} {C s : ℝ}

private def cost (C s : ℝ) (n : ℕ) := C ^ n * (n.factorial : ℝ) ^ s

private theorem positive (hC : 0 < C) (s : ℝ) (n : ℕ) : 0 < cost C s n := by
  have hn := Nat.factorial_pos n
  unfold cost
  positivity

private theorem split_cost (hC : 0 < C) (hs : 0 ≤ s) (m n : ℕ) :
    cost C s (m+n) ≤ cost (C * 2^s) s m * cost (C * 2^s) s n := by
  have hh : ((m+n).factorial : ℝ) ≤ 2^(m+n) * (m.factorial : ℝ) * n.factorial := by
    have h : (m+n).factorial ≤ 2^(m+n) * m.factorial * n.factorial := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hh hs)
    (pow_nonneg hC.le (m+n))).trans_eq ?_
  have he : ((2:ℝ)^(m+n))^s = ((2:ℝ)^s)^(m+n) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (by positivity), he]
  simp only [cost, pow_add, mul_pow]
  ring

private theorem single_sum (hC : 0 < C) (hs : s < 1) (t : ℝ) :
    Summable (fun n => ‖coeff t n‖ * cost C s n) := by
  let r := fun n : ℕ => |t| * C * ((n : ℝ) + 1) ^ (s-1)
  have ht : Tendsto r atTop (𝓝 0) := by
    have hv : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [r, Function.comp_def, neg_sub, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp hv).const_mul (|t| * C)
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  have he : ‖coeff t (n+1)‖ * cost C s (n+1) = r n * (‖coeff t n‖ * cost C s n) := by
    have hn' : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hm : 0 < (n : ℝ) + 1 := by positivity
    have he (k : ℕ) : ‖coeff t k‖ = |t|^k / (k.factorial : ℝ) := by
      simp only [coeff, norm_div, norm_pow, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one,
        Complex.norm_natCast]
    simp only [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      cost, r, Real.rpow_sub_one hm.ne', Real.mul_rpow hm.le hn'.le, pow_succ]
    field_simp
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (positive hC s _).le),
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (positive hC s _).le), he]
  exact mul_le_mul_of_nonneg_right hn (mul_nonneg (norm_nonneg _) (positive hC s _).le)

private theorem estimate (hC : 0 < C) (hs : 0 ≤ s) (hl : s < 1)
    (w : Script P) (k : ℕ) :
    Summable (fun n => ‖weight w n‖ * cost C s ((monomial w n).length + k)) := by
  induction w generalizing C with
  | nil =>
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [weight, hn]
  | cons a w ih =>
    let B := C * 2 ^ s
    have hb : 0 < B := by unfold B; positivity
    have ht := (single_sum hb hl a.1).mul_of_nonneg (ih hb)
      (fun n => mul_nonneg (norm_nonneg _) (positive hb s _).le)
      (fun n => mul_nonneg (norm_nonneg _) (positive hb s _).le)
    apply Nat.pairEquiv.summable_iff.mp
    refine ht.of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (positive hC s _).le) ?_
    rintro ⟨m,n⟩
    change ‖weight (a :: w) (Nat.pair m n)‖ *
        cost C s ((monomial (a :: w) (Nat.pair m n)).length + k) ≤
      ‖coeff a.1 m‖ * cost B s m * (‖weight w n‖ * cost B s ((monomial w n).length + k))
    rw [weight_pair, monomial_pair, norm_mul, List.length_append,
      List.length_replicate, Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (split_cost hC hs m ((monomial w n).length+k))
      (mul_nonneg (norm_nonneg (coeff a.1 m)) (norm_nonneg (weight w n)))).trans_eq
      (mul_mul_mul_comm _ _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}

private theorem letters_of_mem {p : Letter P} {w : Script P} {n : ℕ}
    (h : p ∈ monomial w n) : p ∈ w.map Prod.snd := by
  induction w generalizing n with
  | nil => simp [monomial] at h
  | cons a w ih =>
    rw [monomial, List.mem_append] at h
    rw [List.map_cons, List.mem_cons]
    exact h.imp (fun hp => (List.mem_replicate.mp hp).2) ih

theorem Growth.series (h : Growth W P) (hr : J.IsRegular) (had : ∀ a, J.adjoint a = a)
    (hw : J.Represents W) : Series J P := by
  intro w u
  let F := w.map Prod.snd ++ u
  obtain ⟨C,s,hC,hs,hl,hb⟩ := h {p | p ∈ F} F.finite_toSet
  have hk (v : List (Letter P)) (hv : ∀ p ∈ v, p ∈ F) : ‖vector J v‖ ≤ cost C s v.length := by
    have ht := hb v hv
    rw [Reeh.pairing_vector hr had hw] at ht
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact ht
  have hm (n) : ∀ p ∈ monomial w n ++ u, p ∈ F := by
    intro p hp
    exact List.mem_append.mpr ((List.mem_append.mp hp).imp_left letters_of_mem)
  have hm' (n) : ∀ p ∈ (monomial w n).reverse ++ u, p ∈ F := by
    simpa only [List.mem_append, List.mem_reverse] using hm n
  have H := estimate hC hs hl w u.length
  constructor
  · refine H.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [norm_smul, ← List.length_append]
    exact mul_le_mul_of_nonneg_left (hk _ (hm n)) (norm_nonneg _)
  · refine H.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have he := hk _ (hm' n)
    rw [List.length_append, List.length_reverse] at he
    rw [norm_smul, norm_conj]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire
end
