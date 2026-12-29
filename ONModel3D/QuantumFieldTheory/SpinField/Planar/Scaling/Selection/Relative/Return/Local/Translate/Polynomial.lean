module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! The final discrete step of translation invariance: finite order
differences give a polynomial, and a limit on a divergent subsequence
forces that polynomial to be constant. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Filter Polynomial Finset
open scoped Topology

private theorem polynomial_of_forwardDiff {f : ℕ → ℝ} {m : ℕ}
    (h : (fwdDiff (1:ℕ))^[m] f = 0) :
    ∃ P : ℝ[X], ∀ n : ℕ, f n = P.eval (n:ℝ) := by
  let c (k : ℕ) := (fwdDiff (1:ℕ))^[k] f 0
  let P := ∑ k ∈ range m, C (c k / k.factorial) * descPochhammer ℝ k
  have hz (i : ℕ) : (fwdDiff (1:ℕ))^[i] (0 : ℕ → ℝ) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih]
      exact funext fun _ => sub_self _
  have hc (k : ℕ) (hk : m ≤ k) : c k = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [c,add_comm m i,Function.iterate_add_apply,h,hz,Pi.zero_apply]
  refine ⟨P,fun n => ?_⟩
  let N := max (n+1) m
  calc
    _ = ∑ k ∈ range (n+1), (n.choose k : ℝ) * c k := by
      simpa only [zero_add,smul_eq_mul,nsmul_eq_mul,mul_one] using
        shift_eq_sum_fwdDiff_iter (1:ℕ) f n 0
    _ = ∑ k ∈ range N, (n.choose k : ℝ) * c k := by
      refine sum_subset (range_mono (le_max_left ..)) fun k _ hk => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk),Nat.cast_zero,zero_mul]
    _ = ∑ k ∈ range m, (n.choose k : ℝ) * c k := by
      symm
      refine sum_subset (range_mono (le_max_right ..)) fun k _ hk => ?_
      rw [hc k (by simpa using hk),mul_zero]
    _ = P.eval (n:ℝ) := by
      change _ = evalRingHom (n:ℝ) (∑ k ∈ range m, C (c k / k.factorial) * descPochhammer ℝ k)
      rw [map_sum]
      refine sum_congr rfl fun k _ => ?_
      change _ = (C (c k / k.factorial) * descPochhammer ℝ k).eval (n:ℝ)
      rw [eval_mul,eval_C]
      rw [Nat.cast_choose_eq_descPochhammer_div]
      simp only [div_eq_mul_inv]
      ac_rfl

/-- Along an escaping subsequence, a finite limit forces a real
sequence with vanishing finite differences to be constant. -/
theorem constant_of_forwardDiff {f : ℕ → ℝ} {m : ℕ}
    (h : (fwdDiff (1:ℕ))^[m] f = 0)
    {I : Type*} {l : Filter I} [NeBot l] {k : I → ℕ}
    (hk : Tendsto k l atTop) {z : ℝ} (ht : Tendsto (f ∘ k) l (𝓝 z)) :
    ∀ n, f n = z := by
  obtain ⟨P,hP⟩ := polynomial_of_forwardDiff h
  have hdeg : P.natDegree = 0 := by
    by_contra hne
    have hp : 0 < P.degree := lt_of_not_ge fun hd => hne (natDegree_eq_zero_iff_degree_le_zero.mpr hd)
    have h₁ : Tendsto (fun i => ‖(k i:ℝ)‖) l atTop :=
      tendsto_norm_atTop_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
    have h₂ : Tendsto (fun i => ‖P.eval (k i:ℝ)‖) l atTop := P.tendsto_norm_atTop hp h₁
    have h₃ : Tendsto (fun i => ‖P.eval (k i:ℝ)‖) l (𝓝 ‖z‖) := by
      simpa only [Function.comp_apply,hP] using ht.norm
    have h₄ := h₂.eventually_ge_atTop (‖z‖+1)
    have h₅ := (tendsto_order.1 h₃).2 (‖z‖+1) (lt_add_one _)
    exact (h₄.and h₅).exists.elim fun _ hh => (not_lt_of_ge hh.1) hh.2
  have hf (n : ℕ) : f n = P.coeff 0 := by rw [hP n,eq_C_of_natDegree_eq_zero hdeg,eval_C,coeff_C_zero]
  have hc : Tendsto (fun _ : I => P.coeff 0) l (𝓝 z) := ht.congr fun i => hf (k i)
  have hz : P.coeff 0 = z := tendsto_nhds_unique tendsto_const_nhds hc
  exact fun n => (hf n).trans hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
