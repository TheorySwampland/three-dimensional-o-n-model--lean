module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A continuous reading from a nested sequence of finite reports.
For cylinder tests the true average is obtained by restoring the
rejected terms on finitely many layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping

open Asymptotics Real Filter Finset
open scoped Topology

open scoped Classical

/-- Nested real finite reports, indexed starting at a common trivial
record. The projection of a test on the current finite report is a
linear reading of the test. The two laws use the same projections. -/
structure Tower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  law : ℕ → Pair
  total : ∀ n, ∑ x ∈ (law n).atoms, (law n).q x = 1
  start : ∀ x ∈ (law 0).atoms, (law 0).p x = (law 0).q x
  parent : ∀ n, (law (n+1)).Ω → (law n).Ω
  maps : ∀ n x, x ∈ (law (n+1)).atoms → parent n x ∈ (law n).atoms
  marginal : ∀ (n : ℕ) y, y ∈ (law n).atoms →
    (∑ x ∈ (law (n+1)).atoms with parent n x = y,
      ((law (n+1)).p x - (law (n+1)).q x)) = (law n).p y - (law n).q y
  read : ∀ n, (law n).Ω → E →L[ℝ] ℝ

namespace Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Tower E) {w : ℕ → ℝ} {C : ℝ}

def increment (n : ℕ) (x : (T.law (n+1)).Ω) :=
  T.read (n+1) x - T.read n (T.parent n x)

def piece (n : ℕ) : E →L[ℝ] ℝ :=
  ∑ x ∈ (T.law (n+1)).atoms, clip ((T.law (n+1)).p x) ((T.law (n+1)).q x) • T.increment n x

theorem piece_apply (n : ℕ) (f : E) :
    T.piece n f = value (T.law (n+1)) (fun x => T.increment n x f) := by
  rw [piece,_root_.sum_apply]
  rfl

def load (w : ℕ → ℝ) (n : ℕ) (f : E) :=
  w n * square (T.law (n+1)) (fun x => T.increment n x f)

/-- A bound on finite sums of weighted square norms of projection
increments. Only this bound on each test is required. -/
structure Control (w : ℕ → ℝ) (C : ℝ) : Prop where
  weight : ∀ n, 1 ≤ w n
  price : 0 ≤ C
  finite : ∀ f N, ∑ n ∈ range N, T.load w n f ≤ C * ‖f‖

variable {T}

theorem Control.basic (h : T.Control w C) (n : ℕ) (f : E) :
    ‖T.piece n f‖ ≤ T.load w n f := by
  rw [Real.norm_eq_abs,piece_apply]
  exact (bounded _ (T.total _) _).trans (le_mul_of_one_le_left (sqrt_nonneg _) (h.weight n))

theorem Control.absolute (h : T.Control w C) (f : E) :
    Summable (fun n => ‖T.piece n f‖) := by
  refine summable_of_sum_range_le (c := C*‖f‖) (fun _ => norm_nonneg _) ?_
  intro N
  exact (sum_le_sum (fun n _ => h.basic n f)).trans (h.finite f N)

theorem Control.summable (h : T.Control w C) (f : E) :
    Summable (fun n => T.piece n f) := (h.absolute f).of_norm

def Control.series (h : T.Control w C) : E →ₗ[ℝ] ℝ where
  toFun f := ∑' n, T.piece n f
  map_add' f g := by
    simp only [map_add]
    exact (h.summable f).tsum_add (h.summable g)
  map_smul' a f := by
    simp only [map_smul, RingHom.id_apply, smul_eq_mul]
    exact (h.summable f).tsum_mul_left a

theorem Control.estimate (h : T.Control w C) {A : ℝ} (hA : 0 ≤ A)
    (he : ∀ n f, ‖T.piece n f‖ ≤ A * T.load w n f) (f : E) :
    ‖h.series f‖ ≤ A*C * ‖f‖ := by
  refine (norm_tsum_le_tsum_norm (h.absolute f)).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) ?_)
  intro N
  refine (sum_le_sum (fun n _ => he n f)).trans ?_
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.finite _ _) hA

/-- A continuous signed correction obtained by summing on each
test separately, without interchanging an operator norm and a sum. -/
def Control.correction (h : T.Control w C) : E →L[ℝ] ℝ :=
  h.series.mkContinuous C fun f => by
    simpa only [one_mul] using h.estimate zero_le_one (fun n x => by
      rw [one_mul]; exact h.basic n x) f

theorem Control.apply (h : T.Control w C) (f : E) :
    h.correction f = ∑' n, T.piece n f := rfl

theorem Control.bound (h : T.Control w C) {d : ℝ} (hd : 0 ≤ d)
    (he : ∀ n, (T.law (n+1)).moment 2 ≤ (w n * d)^2) :
    ‖h.correction‖ ≤ 6*d*C := by
  have hC := h.price
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  refine h.estimate (by positivity : 0 ≤ 6*d) ?_ f
  intro n x
  rw [piece_apply,Real.norm_eq_abs,load]
  exact (Clipping.bound _ (mul_nonneg (zero_le_one.trans (h.weight _)) hd) (he n) _).trans_eq
    (by ring)

theorem Control.constant (h : T.Control w C) {e : E}
    (he : ∀ n x, x ∈ (T.law n).atoms → T.read n x e = 1) : h.correction e = 0 := by
  have hz (n : ℕ) : T.piece n e = 0 := by
    rw [piece_apply,value]
    refine sum_eq_zero fun x hx => ?_
    rw [increment,_root_.sub_apply,he _ _ hx,he _ _ (T.maps n x hx),sub_self,mul_zero]
  simp [h.apply,hz]

variable (T)

def full (n : ℕ) (f : E) := direct (T.law n) (fun x => T.read n x f)

theorem telescope (f : E) (N : ℕ) :
    (∑ n ∈ range N, direct (T.law (n+1)) (fun x => T.increment n x f)) = T.full N f := by
  induction N with
  | zero =>
    rw [sum_range_zero,full,direct]
    symm
    exact sum_eq_zero fun x hx => by rw [T.start x hx,sub_self,zero_mul]
  | succ n ih =>
    have he : (∑ x ∈ (T.law (n+1)).atoms,
        ((T.law (n+1)).p x - (T.law (n+1)).q x) * T.read n (T.parent n x) f) = T.full n f := by
      rw [← sum_fiberwise_of_maps_to (T.maps n),full,direct]
      refine sum_congr rfl fun y hy => ?_
      rw [← T.marginal n y hy,sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    rw [sum_range_succ,ih,← he]
    simp only [direct,increment,_root_.sub_apply,mul_sub,sum_sub_distrib,full]
    abel

variable {T}

/-- If a cylinder is already known at level N, its entire error is a
finite sum of rejected likelihood increments. -/
theorem Control.cylinder (h : T.Control w C) (f : E) {N : ℕ} {B : ℝ}
    (hb : ∀ n < N, ∀ x ∈ (T.law (n+1)).atoms, |T.increment n x f| ≤ B)
    (ht : ∀ n ≥ N, ∀ x ∈ (T.law (n+1)).atoms, T.increment n x f = 0)
    (k : ℕ) :
    |h.correction f - T.full N f| ≤
      2 * 3^k * B * ∑ n ∈ range N, (T.law (n+1)).moment k := by
  have hz (n : ℕ) (hn : n ∉ range N) : T.piece n f = 0 := by
    rw [piece_apply,value]
    exact sum_eq_zero fun x hx => by rw [ht n (le_of_not_gt (mt mem_range.mpr hn)) x hx,mul_zero]
  rw [h.apply,tsum_eq_sum hz,← T.telescope,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  rw [piece_apply]
  exact bias _ _ (hb n (mem_range.mp hn)) k

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping
