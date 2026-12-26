module

public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Arc
public import ONModel3D.StatisticalMechanics.Cylinder.Concentration.Gaussian
import Mathlib.Tactic

/-! Apply Gaussian domination to the vertical currents carried by time arcs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration

open MeasureTheory Finset
open scoped InnerProductSpace

open Direction FixedCenter
open Cylinder.Periodic (T slice law)
open FixedCenter.Large (prismMap)
open PhaseDiagram (torusMean)

variable {n : ℕ} [NeZero n] {N L : ℕ+} {β : ℝ}

def table (L : ℕ+) (t : ℝ) (q : ZMod n → ℝ) (e : T n L × Fin 3) : ℝ :=
  if e.2 = 0 then t / L.val ^ 2 * q e.1.1 else 0

theorem table_sum (σ : T n L → Spin N) (c : Fin N) (t : ℝ) (q : ZMod n → ℝ) :
    ∑ e, table L t q e * ((σ e.1).val c - (σ (Large.target (prismMap n L.val) e)).val c) =
      t * ∑ u, q u * (layerMean (slice u σ) c - layerMean (slice (u+1) σ) c) := by
  rw [Fintype.sum_prod_type]
  simp only [table, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have h (x : ZMod L.val × ZMod L.val) :
      Large.target (prismMap n L.val) ((u,x),0) = (u+1,x) := by
    change (u,x) + Large.Spectrum.step (prismMap n L.val) 0 = _
    rw [Large.Spectrum.step_zero]
    exact Prod.ext rfl (add_zero x)
  simp only [h, ← mul_sum, sum_sub_distrib, layer_coord, div_eq_mul_inv]
  ring

theorem table_cost (L : ℕ+) (t : ℝ) (q : ZMod n → ℝ) (hq : ∀ j, |q j| ≤ 1) :
    ∑ e, table L t q e ^ 2 ≤ 3 * n * t ^ 2 / L.val ^ 2 := by
  have hL : (0 : ℝ) < L.val := by exact_mod_cast L.pos
  have h (e : T n L × Fin 3) : table L t q e ^ 2 ≤ (t / L.val ^ 2)^2 := by
    unfold table
    split
    · rw [mul_pow]
      apply mul_le_of_le_one_right (sq_nonneg _)
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hq e.1.1) 2
    · simpa using sq_nonneg (t / L.val ^ 2)
  refine (sum_le_sum fun e _ => h e).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [T, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem flow (N L : ℕ+) (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (c : Fin N) (t : ℝ) (q : ZMod n → ℝ) (hq : ∀ j, |q j| ≤ 1) :
    (∫ σ, Real.exp (t * ∑ u, q u *
        (layerMean (slice u σ) c - layerMean (slice (u+1) σ) c)) ∂law N L β n) ≤
      Real.exp (3 * n / (2 * β * L.val ^ 2) * t ^ 2) := by
  have h := gaussian hβ hn hL c (table L t q)
  simp only [table_sum] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  refine (div_le_div_of_nonneg_right (table_cost L t q hq) (by positivity : 0 ≤ 2*β)).trans_eq ?_
  ring

theorem between_exp (N L : ℕ+) (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (j k : ZMod n) (c : Fin N) (t : ℝ) :
    (∫ σ, Real.exp (t * (layerMean (slice j σ) - layerMean (slice k σ)) c) ∂law N L β n) ≤
      Real.exp (3 * n / (2 * β * L.val ^ 2) * t ^ 2) := by
  have h := flow N L hβ hn hL c t (arc j k) (arc_bound j k)
  simpa only [PiLp.sub_apply, arc_sum j k (fun u => layerMean (slice u _) c)] using h

theorem whole_exp (N L : ℕ+) (hβ : 0 < β) (hn : Even n) (hL : Even L.val)
    (j : ZMod n) (c : Fin N) (t : ℝ) :
    (∫ σ, Real.exp (t * (layerMean (slice j σ) - torusMean σ) c) ∂law N L β n) ≤
      Real.exp (3 * n / (2 * β * L.val ^ 2) * t ^ 2) := by
  have h := flow N L hβ hn hL c t (spread j) (spread_bound j)
  simpa only [PiLp.sub_apply, torus_coord, spread_sum j (fun u => layerMean (slice u _) c)] using h


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Concentration
end
