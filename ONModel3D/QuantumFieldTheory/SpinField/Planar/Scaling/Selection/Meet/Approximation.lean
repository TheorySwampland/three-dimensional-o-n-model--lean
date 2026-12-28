module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual conditional projections are optimal finite-cylinder
approximants in the true L² law. This removes all clipped increments
from the assumption on the original test norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open MeasureTheory Reference Asymptotics Filter Finset
open scoped Classical RealInnerProductSpace
open scoped Topology

open Clipping

variable {A : Type} [Fintype A] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Tests A E} {S T : Finset Site}

def Tests.expand (B : Tests A E) (S : Finset Site) (a : (↥S → A) → ℝ) :=
  ∑ x, a x • B.word S x

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

namespace Sample

variable (Q : Sample B q)

theorem average_expand (h : S ⊆ T) (a : (↥S → A) → ℝ) (x : ↥T → A) :
    Q.average T x (B.expand S a) = a (project h x) := by
  simp only [Tests.expand,map_sum,map_smul,Q.known h,smul_eq_mul]
  rw [sum_eq_single_of_mem (project h x) (mem_univ _) ?_,ite_eq_left rfl,mul_one]
  intro y _ hy
  rw [ite_eq_right hy.symm,mul_zero]

theorem test_inner (S : Finset Site) (a : (↥S → A) → ℝ) (f : E) :
    ⟪Q.embed (B.expand S a),Q.embed f⟫ =
      ∑ x, a x * (entries q S x * Q.average S x f) := by
  rw [Tests.expand,map_sum,sum_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,real_inner_smul_left,Q.word]
  change _ = a x * (entries q S x * ((entries q S x)⁻¹ *
    ⟪mark q (measurable_event S x),Q.embed f⟫))
  rw [mul_inv_cancel_left₀ (Q.positive S x).ne']

theorem norm_expand (S : Finset Site) (a : (↥S → A) → ℝ) :
    ‖Q.embed (B.expand S a)‖ ^ 2 = ∑ x, entries q S x * a x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,test_inner]
  refine sum_congr rfl fun x _ => ?_
  rw [Q.average_expand (show S ⊆ S from le_rfl)]
  change a x * (entries q S x * a x) = _
  ring

def projection (S : Finset Site) (f : E) := B.expand S fun x => Q.average S x f

theorem average_residual (S : Finset Site) (f : E) (x : ↥S → A) :
    Q.average S x (f - Q.projection S f) = 0 := by
  rw [map_sub,projection,average_expand Q (show S ⊆ S from le_rfl)]
  exact sub_self _

theorem orthogonal (S : Finset Site) (a : (↥S → A) → ℝ) (f : E) :
    ⟪Q.embed (B.expand S a),Q.embed (f - Q.projection S f)⟫ = 0 := by
  rw [test_inner]
  exact sum_eq_zero fun x _ => by rw [average_residual,mul_zero,mul_zero]

theorem best (S : Finset Site) (a : (↥S → A) → ℝ) (f : E) :
    ‖Q.embed (f - Q.projection S f)‖ ≤ ‖Q.embed (f - B.expand S a)‖ := by
  let v := Q.projection S f
  have he : ⟪Q.embed (B.expand S a - v),Q.embed (f-v)⟫ = 0 := by
    rw [map_sub,inner_sub_left]
    exact (congrArg₂ (· - ·) (Q.orthogonal S a f)
      (Q.orthogonal S (fun x => Q.average S x f) f)).trans (sub_self _)
  have hu := norm_sub_sq_real (Q.embed (B.expand S a - v)) (Q.embed (f-v))
  rw [he,mul_zero,sub_zero,← map_sub,sub_sub_sub_cancel_right,map_sub,norm_sub_rev,
    ← map_sub] at hu
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq hu.symm

theorem projection_bound (S : Finset Site) (f : E) :
    (∑ x, entries q S x * Q.average S x f ^ 2) ≤ ‖Q.embed f‖ ^ 2 := by
  let a := fun x => Q.average S x f
  have h := sq_nonneg ‖Q.embed (B.expand S a) - Q.embed f‖
  rw [norm_sub_sq_real,norm_expand,test_inner] at h
  have hh : ∑ x, a x * (entries q S x * Q.average S x f) =
      ∑ x, entries q S x * a x ^ 2 := sum_congr rfl fun x _ => by unfold a; ring
  rw [hh] at h
  change ∑ x, entries q S x * a x ^ 2 ≤ _
  linarith only [h]

theorem increment_le (p : Letters A) (L : Exhaustion) (f : E) (n : ℕ)
    (a : (↥(L.box n) → A) → ℝ) :
    square ((Q.tower p L).law (n+1)) (fun x => (Q.tower p L).increment n x f) ≤
      ‖Q.embed (f - B.expand (L.box n) a)‖ := by
  refine le_trans ?_ (Q.best (L.box n) a f)
  let S := L.box n
  let T := L.box (n+1)
  let g := f - Q.projection S f
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,le_trans (le_of_eq ?_) (Q.projection_bound T g)⟩
  change ∑ x : ↥T → A, entries q T x *
    (Q.average T x f - Q.average S (project (L.increase (Nat.le_succ n)) x) f) ^ 2 = _
  refine sum_congr rfl fun x _ => ?_
  unfold g
  rw [map_sub,projection,Q.average_expand (show S ⊆ T from L.increase (Nat.le_succ n))]

/-- Sufficient approximation property of the test norm. The
approximants may be completely unrelated to the conditional average. -/
def Approximation (L : Exhaustion) (w : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ f N, ∃ a : ∀ n, (↥(L.box n) → A) → ℝ,
    ∑ n ∈ range N, w n * ‖Q.embed (f - B.expand (L.box n) (a n))‖ ≤ C * ‖f‖

theorem control (p : Letters A) {L : Exhaustion} {w : ℕ → ℝ} {C : ℝ}
    (hw : ∀ n, 1 ≤ w n) (hC : 0 ≤ C) (ha : Q.Approximation L w C) :
    (Q.tower p L).Control w C := by
  refine ⟨hw,hC,fun f N => ?_⟩
  obtain ⟨a,he⟩ := ha f N
  exact (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (Q.increment_le p L f n (a n))
    (zero_le_one.trans (hw n))).trans he

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
