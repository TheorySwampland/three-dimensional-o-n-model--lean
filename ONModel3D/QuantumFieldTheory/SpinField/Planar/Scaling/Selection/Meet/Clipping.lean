module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection
import Mathlib.Tactic.Abel

/-! Read the clipped functional on any fixed genuine finite cylinder.
Restoring the rejected mass has arbitrary accuracy, without requiring
that the signed reading be positive on all tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping

open Asymptotics Real Filter Finset
open scoped Topology

open Detection Green Trajectory Posterior Reference

variable {ι A E : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a : ι → ℝ} {w : ℕ → ℕ → ℝ} {C : ℝ}
    {T : ι → ℤ → Tower E} {q : ι → ℤ → E →L[ℝ] ℝ}
    {R : Cylinders A (E →L[ℝ] ℝ)} {t : ι → Table A} {i : ℤ} {S : Finset Site}

/-- Each fixed finite pattern is represented by a test, and is
visible in some finite prefix of the real report tower. -/
def Pattern (l : Filter ι) (T : ι → ℤ → Tower E) (q : ι → ℤ → E →L[ℝ] ℝ)
    (R : Cylinders A (E →L[ℝ] ℝ)) (t : ι → Table A) (i : ℤ) (S : Finset Site) : Prop :=
  ∀ x : ↥S → A, ∃ (f : E) (N : ℕ), (∀ d, R.entry S x d = d f) ∧
    ∀ᶠ s in l, (T s i).Visible N f (t s S x) (q s i f)

theorem Reports.approximate (h : Reports l a T w) (ha : PositiveScale l a)
    (H : ∀ s i, (T s i).Control (w 2) C) (ht : Pattern l T q R t i S) :
    R.Approximates l a (corrected q H) t i S := by
  intro x K
  obtain ⟨f,N,hf,hh⟩ := ht x
  let k := 2*(K+1)
  have he : (fun s => ∑ n ∈ range N, ((T s i).law (n+1)).moment k) =O[l]
      fun s => a s ^ K :=
    IsBigO.fun_sum (A := fun n s => ((T s i).law (n+1)).moment k)
      (fun n _ => h.fixed ha i n K)
  refine IsBigO.trans ?_ (he.const_mul_left (2*3^k))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hh] with s hs
  rw [hf,corrected,_root_.add_apply,Real.norm_eq_abs]
  rw [show q s i f + (H s i).correction f - t s S x =
    (H s i).correction f - (t s S x - q s i f) by abel]
  exact hs.bias (H s i) k

/-- The signed law needed by the detector comparison is a single
choice. It has the required variation, normalization and arbitrary
fixed-order accuracy on every real cylinder. -/
theorem Reports.readings (h : Reports l a T w) (ha : PositiveScale l a)
    (H : ∀ s i, (T s i).Control (w 2) C)
    {e : E} (hQ : ∀ s i, q s i e = 1)
    (h₁ : ∀ s i n x, x ∈ ((T s i).law n).atoms → (T s i).read n x e = 1)
    {t : ι → ℤ → Table A} (ht : ∀ i S, Pattern l T q R (fun s => t s i) i S) :
    (∀ i : Position l a, Input l a (fun s => corrected q H s (i.val s) - q s (i.val s))) ∧
    (∀ i : Position l a, ∀ᶠ s in l, corrected q H s (i.val s) e = 1) ∧
    ∀ i S, R.Approximates l a (corrected q H) (fun s => t s i) i S :=
  ⟨h.input ha H q,fun i => Eventually.of_forall fun s => normalized H hQ h₁ s (i.val s),
    fun i S => h.approximate ha H (ht i S)⟩

/-- The pin and the entire functional input follow from the true
column displacement and the tower estimates. The remaining inputs
concern only the potential and the actual update. -/
theorem Reports.visit {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : Base ι V (E →L[ℝ] ℝ)} {v : ι → ℤ → V} {y : ι → X}
    (h : Reports l a T w) (ha : PositiveScale l a)
    (H : ∀ s i, (T s i).Control (w 2) C) (D : Detector A X)
    (ht : Pattern l T b.law R t 0 D.sites)
    (hy : ∀ᶠ s in l, y s = D.eval (t s) - D.eval (R.table (b.law s 0)))
    (hv : ∀ i : Position l a, Input l a (fun s => v s (i.val s)))
    (hu : b.Taylor l a v (corrected b.law H)) :
    b.Visit (R.operator D) l a y v (corrected b.law H) :=
  (h.approximate ha H ht).visit D hy hv (h.input ha H b.law) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping
