module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Bound
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximation of analytic vectors by sequences with a vanishing forward difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Real Filter Set
open scoped Topology ENNReal NNReal

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n k : ℕ} {a h u t : ℝ} {X : ℝ → H}

open Polynomial

private theorem polynomial (P : Polynomial ℝ) (v : H) (n i : ℕ) :
    (fwdDiff (1:ℕ))^[n] (fun j => P.eval (j:ℝ) • v) i =
      (fwdDiff (1:ℝ))^[n] P.eval (i:ℝ) • v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',fwdDiff,Function.iterate_succ_apply',
      fwdDiff,ih,ih,sub_smul,Nat.cast_add,Nat.cast_one]

private theorem term (a h : ℝ) (p : FormalMultilinearSeries ℝ ℝ H)
    (hk : k < n) :
    (fwdDiff (1:ℕ))^[n] (fun j => p k fun _ => a+(j:ℝ)*h) = 0 := by
  let P := (C a + Polynomial.X * C h)^k
  have hd : P.natDegree < n := by
    unfold P
    rw [natDegree_pow]
    have h₁ : (C a + Polynomial.X * C h).natDegree ≤ 1 := by
      refine natDegree_add_le_of_degree_le ?_ ?_
      · simp
      simpa using natDegree_mul_le (p := Polynomial.X) (q := C h)
    exact (Nat.mul_le_mul_left k h₁).trans_lt (by simpa using hk)
  let v := p k fun _ => 1
  have he : (fun j : ℕ => p k fun _ => a+(j:ℝ)*h) = fun j : ℕ => P.eval (j:ℝ) • v := by
    ext j
    simp [P,v,mul_comm h]
  rw [he]
  ext j
  rw [polynomial,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd,Pi.zero_apply,zero_smul,
    Pi.zero_apply]

theorem taylor (a h : ℝ) (p : FormalMultilinearSeries ℝ ℝ H) (n : ℕ) :
    (fwdDiff (1:ℕ))^[n] (fun j => p.partialSum n (a+(j:ℝ)*h)) = 0 := by
  let f := fun k (j : ℕ) => p k fun _ => a+(j:ℝ)*h
  have he : (fun j : ℕ => p.partialSum n (a+(j:ℝ)*h)) =
      ∑ k ∈ Finset.range n, f k := by
    ext j
    rw [FormalMultilinearSeries.partialSum,Finset.sum_apply]
  rw [he,fwdDiff_iter_finsetSum]
  exact Finset.sum_eq_zero fun _ hk => term a h p (Finset.mem_range.mp hk)

theorem model (hx : AnalyticAt ℝ X u) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ U ∈ 𝓝 u, ∀ᶠ n : ℕ in atTop, ∀ a h : ℝ, (∀ i ≤ 4*n, a+(i:ℝ)*h ∈ U) →
      ∃ y : ℕ → H, (fwdDiff (1:ℕ))^[n] y = 0 ∧ ∀ i ≤ 4*n, ‖X (a+(i:ℝ)*h)-y i‖ ≤ t^n := by
  obtain ⟨p,r,hr⟩ := hx
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.r_pos
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (ENNReal.coe_pos.mp hs)
  obtain ⟨q,hq,D,hD,hd⟩ := hr.uniform_geometric_approx' hs'
  have hp := ht.1
  have he := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul D).eventually_le_const (by simp : D*0 < 1)
  refine ⟨Metric.ball u (t/2*s),Metric.ball_mem_nhds _ (by positivity),?_⟩
  filter_upwards [he] with n hn a h ha
  refine ⟨_,taylor (a-u) h p n,fun i hi => ?_⟩
  let y := a-u+(i:ℝ)*h
  have hy : ‖y‖ < t/2*s := by
    have hj := Metric.mem_ball.mp (ha i hi)
    rw [dist_eq_norm,show a+(i:ℝ)*h-u = y by unfold y; ring] at hj
    exact hj
  have hy' : y ∈ Metric.ball (0:ℝ) s := mem_ball_zero_iff.mpr
    (hy.trans (mul_lt_of_lt_one_left hs₀ (by linarith only [ht.2])))
  have hh : q*(‖y‖/s) ≤ t/2 := (mul_le_of_le_one_left (by positivity) hq.2.le).trans
    ((div_le_iff₀ hs₀).mpr hy.le)
  rw [show a+(i:ℝ)*h = u+y by unfold y; ring]
  refine (hd y hy' n).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hq.1.le (by positivity)) hh _) hD.le).trans ?_)
  rw [show t/2 = 1/2*t by ring,mul_pow,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
