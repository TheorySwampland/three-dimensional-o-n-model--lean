module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Angle
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Graph
import Mathlib.Tactic.Ring

/-! Both kinds of angular terms in the leaf graph use the same
centered estimate. The ordinary arrow mean is precisely the coupling
times the cosine expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram Leaf MeasureTheory

variable {V E : Type}

def charge (u v : E → V) := Arrow.edge (Leaf.src u v) (Leaf.dst V)

def select (b : Bool) (l : Side E → ℝ) (a : Bond E) := if a.2 = b then l a.1 else 0

theorem select_le (b : Bool) {l : Side E → ℝ} (hl : ∀ i, |l i| ≤ 1) (a : Bond E) :
    |select b l a| ≤ 1 := by
  unfold select
  split
  · exact hl _
  · simp

variable [Fintype V] [Fintype E]

def expense (s y : ℝ) (T : Side E → ℝ) :=
  (Real.exp (4*y) + Real.exp (-4*y) - 2) / (2*s) * ∑ i, T i ^ 2

def base (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ)
    (x : Leaf.Vertex V E → Circle) :=
  Real.exp (∑ i, Leaf.logRadial (α i) s (T i)) *
    XY.angleWeight (charge u v) (Leaf.strength α s T) 1 x

theorem logZ_eq (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) :
    logZ u v α 0 s T = G (charge u v) (strength α s T) := by
  rw [logZ, bias_zero, Five.Angular.F, Arrow.Z_zero]
  rfl

theorem density_eq (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) :
    density u v α 0 s T = Real.exp (∑ i, logRadial (α i) s (T i)) *
      XY.partition (charge u v) (strength α s T) 1 := by
  rw [density, Real.exp_add, logZ_eq, G, Real.exp_log (XY.partition_pos _ _ _)]

theorem integral_base (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) :
    ∫ x, base u v α s T x ∂XY.product (Vertex V E) = density u v α 0 s T := by
  rw [density_eq]
  unfold base
  rw [integral_const_mul]
  rfl

theorem mean_eq [DecidableEq V] (u v : E → V) (A : E → ℝ) (e : E) :
    Arrow.mean u v A 0 e = M (Arrow.edge u v) A e := by
  classical
  let q := Arrow.edge u v
  have ht := (XY.Current.hasSum_count q A 1 (e,true)).add
    (XY.Current.hasSum_count q A 1 (e,false))
  change HasSum _ (A e / 2 * XY.fourier q A (1 * q e) +
    A e / 2 * XY.fourier q A (1 * (q e)⁻¹)) at ht
  rw [one_mul, one_mul, XY.Current.fourier_inv, ← add_mul, add_halves] at ht
  rw [Arrow.mean, Arrow.avg, Arrow.law_zero]
  exact (ht.congr_fun fun m => by
    simp only [Arrow.total, XY.Current.count, Nat.cast_add, q, add_mul, mul_comm]).tsum_eq

variable [DecidableEq V] [DecidableEq E] {α T l : Side E → ℝ} {s y : ℝ}

def signal (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (b : Bool)
    (x : Leaf.Vertex V E → Circle) (i : Side E) :=
  Leaf.strength α s T (i,b) * XY.re (charge u v (i,b) x) -
    (if b then Leaf.K u v α 0 s T i else Leaf.C u v α 0 s T i)

def probe (u v : E → V) (α : Side E → ℝ) (s y : ℝ) (b : Bool) (l T : Side E → ℝ)
    (x : Leaf.Vertex V E → Circle) :=
  (y * ∑ i, l i * signal u v α s T b x i - expense s y T) / 3

theorem signal_eq (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (b : Bool)
    (x : Leaf.Vertex V E → Circle) (i : Side E) :
    signal u v α s T b x i = strength α s T (i,b) * XY.re (charge u v (i,b) x) -
      M (charge u v) (strength α s T) (i,b) := by
  cases b <;> simp only [signal, K, C, bias_zero, mean_eq, charge, k, c, Bool.false_eq_true,
    ↓reduceIte]

theorem signal_sum (u v : E → V) (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (b : Bool)
    (l : Side E → ℝ) (x : Leaf.Vertex V E → Circle) :
    ∑ i, l i * signal u v α s T b x i = score (charge u v) (strength α s T) (select b l) x := by
  symm
  rw [score, Fintype.sum_prod_type]
  simp only [select, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, signal_eq]

theorem leaf_test (u v : E → V) (ha : 0 ≤ α) (hs : 0 < s) (hT : Pos T)
    (hy : 0 < y) (hy' : y < 1/4) (b : Bool) (hl : ∀ i, |l i| ≤ 1) :
    XY.angleAverage (charge u v) (strength α s T) 1
      (fun x => Real.exp (y * ∑ i, l i * signal u v α s T b x i -
        gap (charge u v) (strength α s T) y)) ≤ 1 := by
  simp only [signal_sum]
  exact angle_test _ (strength_nonneg ha hs hT.nonneg) (select_le b hl) hy hy'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
