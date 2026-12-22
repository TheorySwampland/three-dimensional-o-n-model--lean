module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Parts
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The Rayleigh inequality gives the sign of each residue. Cancel a common power first, so repeated roots require no perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

def wr (p q : ℝ[X]) := derivative p * q - p * derivative q

def Positive (p q : ℝ[X]) :=
  ∀ t : ℝ, p.eval t ≠ 0 → 0 ≤ (wr p q).eval t

theorem cancel_wr (r p q : ℝ[X]) :
    wr (r*p) (r*q) = r^2 * wr p q := by
  rw [wr,wr,derivative_mul,derivative_mul]
  ring

theorem cancel_positive (h : Positive ((X-C a)^m * ((X-C a)*u)) ((X-C a)^m * q))
    (hp : u.eval a ≠ 0) :
    0 ≤ (wr ((X-C a)*u) q).eval a := by
  have ht : Tendsto (fun t => (wr ((X-C a)*u) q).eval t) (𝓝[≠] a) (𝓝 ((wr ((X-C a)*u) q).eval a)) :=
    (wr ((X-C a)*u) q).continuousAt.continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    ((show ContinuousAt (fun t => u.eval t) a from u.continuousAt).eventually_ne hp).filter_mono
      (nhdsWithin_le_nhds (s := {a}ᶜ))] with t ht hu
  have hn : (X-C a : ℝ[X]).eval t ≠ 0 := by
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr ht
  have hv := h t (by rw [eval_mul,eval_pow,eval_mul]; exact mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero hn hu))
  rw [cancel_wr,eval_mul,eval_pow,eval_pow] at hv
  exact nonneg_of_mul_nonneg_right hv (sq_pos_of_ne_zero (pow_ne_zero _ hn))

theorem local_positive (hp : p ≠ 0) (ha : p.IsRoot a)
    (hd : (X-C a)^(p.rootMultiplicity a - 1) ∣ q)
    (h : Positive p q) :
    ∃ d, 0 ≤ d ∧ Local p q a d := by
  have hm := (rootMultiplicity_pos hp).mpr ha
  let k := p.rootMultiplicity a - 1
  have hk : p.rootMultiplicity a = k+1 := by unfold k; omega
  obtain ⟨u,hu,h₀⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have hn : u.eval a ≠ 0 := fun he => h₀ (dvd_iff_isRoot.mpr he)
  obtain ⟨v,hv⟩ := hd
  have hu' : p = (X-C a)^k * ((X-C a)*u) := by
    rw [← mul_assoc,← pow_succ,← hk]
    exact hu
  have hb : blade p a = (X-C a)^k * u := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [mul_blade ha,hu',mul_left_comm]
  have hw : 0 ≤ (wr ((X-C a)*u) v).eval a := by
    refine cancel_positive (m := k) ?_ ?_
    · rw [← hu',show (X-C a)^k * v = q from hv.symm]
      exact h
    exact hn
  simp only [wr,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
    eval_sub,eval_add,eval_mul,eval_X,eval_C,sub_self,zero_mul,one_mul,add_zero] at hw
  let d := v.eval a / u.eval a
  have hd' : 0 ≤ d := by
    rw [show d = (u.eval a * v.eval a)/(u.eval a)^2 by unfold d; field_simp]
    exact div_nonneg hw (sq_nonneg _)
  refine ⟨d,hd',?_⟩
  have hh : X-C a ∣ v - C d * u := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_sub,eval_mul,eval_C,div_mul_cancel₀ _ hn,sub_self]
  rw [Local,hb,hk,pow_succ,hv,mul_left_comm (C d),← mul_sub]
  exact mul_dvd_mul_left _ hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
