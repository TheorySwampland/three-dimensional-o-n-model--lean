module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Product
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expand the optical coefficient along a signed increment using Taylor's theorem
on the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Critical NonGaussian MeasureTheory Filter Set Real
open Equator.Quiet.Profile (codim smooth smooth_zero smooth_contDiff smooth_deriv
  bump bump_smooth bump_compact bump_support)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : ℝ → ℝ}

variable {n k : ℕ} {A x d : ℝ}

def term (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ) (x d : ℝ) :=
  iteratedDeriv k (codim ν) x * d^k / k.factorial

theorem term_bound (h : Uniform ν n A) (hk : k ≤ n) (x : ℝ) (hd : |d| ≤ 1) :
    |term ν k x d| ≤ A := by
  rw [term,abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < (k.factorial:ℝ))]
  have hm : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  exact (div_le_self (by positivity) hm).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hd)).trans (h.2 k hk x))

theorem term_continuous (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ => term ν k p.1 p.2) :=
  (((optical_smooth hν).continuous_iteratedDeriv k (by simp)).comp continuous_fst |>.mul
    (continuous_snd.pow k)).div_const _

theorem optical (hν : IsFreeBoundaryState betaChi ν) (h : Uniform ν (n+1) A)
    (x : ℝ) (hd : |d| ≤ 1) (t : ℝ) :
    |codim ν (x+t*d) - ∑ k ∈ Finset.range (n+1), t^k * term ν k x d| ≤ A*|t|^(n+1) := by
  let f := fun u : ℝ => codim ν (x+t*d*u)
  let I := Icc (0:ℝ) 1
  have hc : ContDiff ℝ ∞ (fun u : ℝ => codim ν (x+u)) :=
    (optical_smooth hν).comp (contDiff_const.add contDiff_id)
  have hf : ContDiff ℝ ∞ f := hc.comp (contDiff_const.mul contDiff_id)
  have he (k : ℕ) {u : ℝ} (hu : u ∈ I) :
      iteratedDerivWithin k f I u = (t*d)^k * iteratedDeriv k (codim ν) (x+t*d*u) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc one_pos)
      (hf.contDiffAt.of_le (by simp)) hu]
    have hh := iteratedDeriv_comp_const_smul (hc.of_le (by simp) :
      ContDiff ℝ k (fun u : ℝ => codim ν (x+u))) (t*d)
    rw [iteratedDeriv_comp_const_add] at hh
    exact congrFun hh u
  have hh : 0 ≤ A := zero_le_one.trans h.1
  have hb (u : ℝ) (hu : u ∈ I) :
      ‖iteratedDerivWithin (n+1) f I u‖ ≤ A*|t|^(n+1) := by
    rw [he _ hu,Real.norm_eq_abs,abs_mul,abs_pow,abs_mul,mul_comm]
    exact mul_le_mul (h.2 _ le_rfl _) (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (abs_nonneg _) hd) _) (by positivity) hh
  have hp : taylorWithinEval f n I 0 1 =
      ∑ k ∈ Finset.range (n+1), t^k * term ν k x d := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [he k (left_mem_Icc.mpr zero_le_one),term,mul_pow]
    simp only [sub_zero,one_pow,mul_zero,add_zero,smul_eq_mul]
    ring
  have hv := taylor_mean_remainder_bound (hf.of_le (by simp)).contDiffOn
    (right_mem_Icc.mpr zero_le_one) hb
  rw [hp] at hv
  have hx : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  simpa only [Real.norm_eq_abs,sub_zero,one_pow,mul_one,f] using hv.trans
    (div_le_self (by positivity) hx)

theorem jet_optical (hν : IsFreeBoundaryState betaChi ν) (h : Uniform ν (n+1) A)
    (x : ℝ) (hd : |d| ≤ 1) :
    Jet (n+1) (((n:ℝ)+1)*A) (fun t => codim ν (x+t*d)) := by
  let c := fun k => term ν k x d
  let p := fun t => ∑ k ∈ Finset.range (n+1), t^k*c k
  have hA := zero_le_one.trans h.1
  have hb : A ≤ ((n:ℝ)+1)*A := le_mul_of_one_le_left hA (by simp)
  refine ⟨p,⟨fun k => if k < n+1 then c k else 0,?_,?_⟩,fun t _ =>
    (optical hν h x hd t).trans (mul_le_mul_of_nonneg_right hb (by positivity))⟩
  · intro k
    by_cases hk : k < n+1
    · simpa only [ite_eq_left hk] using (term_bound h hk.le x hd).trans hb
    simpa only [ite_eq_right hk,abs_zero] using hA.trans hb
  intro t _
  have he : HasSum (fun k => (if k < n+1 then c k else 0)*t^k)
      (∑ k ∈ Finset.range (n+1), (if k < n+1 then c k else 0)*t^k) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range (n+1))
    (f := fun k => (if k < n+1 then c k else 0)*t^k) (by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [ite_eq_right hk,zero_mul])
  convert! he using 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ite_eq_left (Finset.mem_range.mp hk),mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
