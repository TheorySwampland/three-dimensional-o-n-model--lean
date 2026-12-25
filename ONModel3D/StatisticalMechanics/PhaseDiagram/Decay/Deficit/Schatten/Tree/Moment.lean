module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

/-! Moment norms on a finite probability tree: monotonicity, the inequalities of Hölder
and Minkowski, and the contraction by conditional means, used in positive/dominance.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree

open Finset

variable {Ω : Type} [Fintype Ω] (T : Tree Ω) {X Y : Ω → ℝ} {p q : ℝ} {s t : ℕ}

theorem moment_nonneg (p : ℝ) (X : Ω → ℝ) : 0 ≤ T.moment p X :=
  Real.rpow_nonneg (mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

theorem moment_rpow (hp : 0 < p) (X : Ω → ℝ) :
    T.moment p X ^ p = T.mean fun ω => |X ω| ^ p := by
  rw [moment, one_div, Real.rpow_inv_rpow
    (mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hp.ne']

theorem moment_le_iff (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
    T.moment p X ≤ c ↔ T.mean (fun ω => |X ω| ^ p) ≤ c ^ p := by
  rw [← T.moment_rpow hp X, Real.rpow_le_rpow_iff (T.moment_nonneg p X) hc hp]

variable {T} in
theorem moment_mono (hp : 0 ≤ p) (h : ∀ ω, |X ω| ≤ |Y ω|) : T.moment p X ≤ T.moment p Y :=
  Real.rpow_le_rpow (mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (mean_mono fun ω => Real.rpow_le_rpow (abs_nonneg _) (h ω) hp) (one_div_nonneg.2 hp)

theorem moment_abs (p : ℝ) (X : Ω → ℝ) : T.moment p (fun ω => |X ω|) = T.moment p X := by
  simp only [moment, abs_abs]

variable {T} in
theorem moment_le_of_le (hp : 0 < p) {c : ℝ} (h : ∀ ω, |X ω| ≤ c) (hc : 0 ≤ c) :
    T.moment p X ≤ c := by
  rw [T.moment_le_iff hp hc, ← T.mean_const (c ^ p)]
  exact mean_mono fun ω => Real.rpow_le_rpow (abs_nonneg _) (h ω) hp.le

theorem moment_const (hp : 0 < p) (a : ℝ) : T.moment p (fun _ => a) = |a| := by
  rw [moment, T.mean_const, one_div, Real.rpow_rpow_inv (abs_nonneg a) hp.ne']

theorem moment_smul (hp : 0 < p) (c : ℝ) (X : Ω → ℝ) :
    T.moment p (fun ω => c * X ω) = |c| * T.moment p X := by
  simp only [moment, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), T.mean_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _), one_div,
    Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

/-- The moment norm of a power. -/
theorem moment_pow (hp : 0 < p) (hq : 0 < q) (X : Ω → ℝ) :
    T.moment p (fun ω => |X ω| ^ q) = T.moment (q * p) X ^ q := by
  simp only [moment, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q),
    ← Real.rpow_mul (abs_nonneg _)]
  rw [← Real.rpow_mul (mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1
  field_simp

/-- The moment norms increase with the exponent. -/
theorem moment_le_moment (hp : 0 < p) (h : p ≤ q) (X : Ω → ℝ) :
    T.moment p X ≤ T.moment q X := by
  have hq := hp.trans_le h
  rw [← Real.rpow_le_rpow_iff (T.moment_nonneg p X) (T.moment_nonneg q X) hq, T.moment_rpow hq]
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow univ T.weight (fun ω => |X ω| ^ p)
    (fun ω _ => (T.pos ω).le) T.total (fun ω _ => Real.rpow_nonneg (abs_nonneg _) _)
    ((one_le_div hp).2 h)
  simp only [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ q hp.ne'] at h1
  refine le_of_eq_of_le ?_ h1
  rw [moment, ← Real.rpow_mul (mean_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _), mean,
    one_div_mul_eq_div]

private theorem sum_weight (hp : 0 < p) (X : Ω → ℝ) :
    ∑ ω, |T.weight ω ^ (1/p) * X ω| ^ p = T.mean fun ω => |X ω| ^ p := by
  refine sum_congr rfl fun ω _ => ?_
  have h := (T.pos ω).le
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h _), Real.mul_rpow (Real.rpow_nonneg h _)
    (abs_nonneg _), one_div, Real.rpow_inv_rpow h hp.ne']

/-- Hölder's inequality. -/
theorem mean_abs_mul_le (h : p.HolderConjugate q) (X Y : Ω → ℝ) :
    T.mean (fun ω => |X ω * Y ω|) ≤ T.moment p X * T.moment q Y := by
  have h1 := Real.inner_le_Lp_mul_Lq univ (fun ω => T.weight ω ^ (1/p) * |X ω|)
    (fun ω => T.weight ω ^ (1/q) * |Y ω|) h
  rw [T.sum_weight h.pos, T.sum_weight h.symm.pos] at h1
  simp only [abs_abs] at h1
  refine le_of_eq_of_le (sum_congr rfl fun ω _ => ?_) h1
  have h2 : T.weight ω ^ (1/p) * T.weight ω ^ (1/q) = T.weight ω := by
    rw [← Real.rpow_add (T.pos ω), one_div, one_div, h.inv_add_inv_eq_one, Real.rpow_one]
  simp only [abs_mul]
  linear_combination -|X ω| * |Y ω| * h2

theorem mean_mul_le (h : p.HolderConjugate q) (X Y : Ω → ℝ) :
    T.mean (fun ω => X ω * Y ω) ≤ T.moment p X * T.moment q Y :=
  (mean_mono fun _ => le_abs_self _).trans (T.mean_abs_mul_le h X Y)

/-- Minkowski's inequality. -/
theorem moment_add_le (hp : 1 ≤ p) (X Y : Ω → ℝ) :
    T.moment p (fun ω => X ω + Y ω) ≤ T.moment p X + T.moment p Y := by
  have h1 := Real.Lp_add_le univ (fun ω => T.weight ω ^ (1/p) * X ω)
    (fun ω => T.weight ω ^ (1/p) * Y ω) hp
  simp only [← mul_add] at h1
  rwa [T.sum_weight (by linarith), T.sum_weight (by linarith), T.sum_weight (by linarith)] at h1

theorem moment_zero (hp : 0 < p) : T.moment p (fun _ => 0) = 0 := by
  rw [T.moment_const hp, abs_zero]

theorem moment_sum_le {ι : Type} (hp : 1 ≤ p) (I : Finset ι) (X : ι → Ω → ℝ) :
    T.moment p (fun ω => ∑ i ∈ I, X i ω) ≤ ∑ i ∈ I, T.moment p (X i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty, T.moment_zero (by linarith), le_refl]
  | insert i I hi h =>
    simp only [sum_insert hi]
    exact (T.moment_add_le hp _ _).trans (by gcongr)

/-- The conditional mean contracts the moment norm. -/
theorem moment_cond_le (hp : 1 ≤ p) (s : ℕ) (X : Ω → ℝ) :
    T.moment p (T.cond s X) ≤ T.moment p X := by
  have hp0 : 0 < p := by linarith
  rw [T.moment_le_iff hp0 (T.moment_nonneg p X), T.moment_rpow hp0,
    ← T.mean_cond s fun ω => |X ω| ^ p]
  exact mean_mono fun ω => (Real.rpow_le_rpow (abs_nonneg _) (abs_cond_le X ω) hp0.le).trans
    (map_cond_le (convexOn_rpow hp) (fun ω => abs_nonneg (X ω)) ω)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree
end
