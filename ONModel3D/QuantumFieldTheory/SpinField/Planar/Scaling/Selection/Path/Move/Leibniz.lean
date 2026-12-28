module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Differential
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! A correction is differentiated before passing to the quotient.
The differentiated multiplier remains multiplied by the drift. The
undifferentiated multiplier times the derivative of the drift is the
term that cancels in the response equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {A : Family ι X (X →L[ℝ] E)} {u : Family ι X X}

open Secant

private def slot (p : FormalMultilinearSeries ℝ X E) (x : X) : ℕ → X →L[ℝ] E
  | 0 => 0
  | n+1 => p.derivSeries n (fun _ => x)

private theorem term_derivative (p : FormalMultilinearSeries ℝ X E) (x : X) (n : ℕ) :
    HasFDerivAt (fun y => p n (fun _ => y)) (slot p x n) x := by
  cases n with
  | zero =>
    rw [show (fun y : X => p 0 (fun _ => y)) = (fun _ => origin p) by
      funext y; exact congrArg (p 0) (Subsingleton.elim _ _)]
    exact hasFDerivAt_const _ _
  | succ n =>
    have h := (derivative_partialSum p (n+1) x).sub (derivative_partialSum p n x)
    have he : p.partialSum (n+1+1) - p.partialSum (n+1) =
        fun y => p (n+1) (fun _ => y) := by
      funext y
      rw [Pi.sub_apply, FormalMultilinearSeries.partialSum, sum_range_succ,
        FormalMultilinearSeries.partialSum, add_sub_cancel_left]
    rw [he] at h
    simpa only [FormalMultilinearSeries.partialSum, sum_range_succ, add_sub_cancel_left,
      slot] using h

private theorem product_derivative_diag (u : Family ι X X)
    (B : Family ι X (X →L[ℝ] X →L[ℝ] E))
    (hB : ∀ s i x, B s i (fun _ => x) = (derivative A s i (fun _ => x)).flip)
    (s : ι) (n : ℕ) (x : X) :
    (derivative (Series.apply A u) - (A ⋄ derivative u)) s n (fun _ => x) =
      Series.apply B u s n (fun _ => x) := by
  let T (i : ℕ) := (A s i fun _ => x).comp (slot (u s) x (n+1-i))
  let R (i : ℕ) := (slot (A s) x i).flip (u s (n+1-i) fun _ => x)
  have hd : HasFDerivAt
      (fun y => Series.apply A u s (n+1) (fun _ => y))
      (∑ i ∈ range (n+2), (T i + R i)) x := by
    simp only [Series.apply, Series.diag, ContinuousLinearMap.id_apply]
    exact HasFDerivAt.fun_sum fun i _ =>
      (term_derivative (A s) x i).clm_apply (term_derivative (u s) x (n+1-i))
  have ht : ∑ i ∈ range (n+2), T i = (A ⋄ derivative u) s n (fun _ => x) := by
    rw [sum_range_succ, show T (n+1) = 0 by simp [T, slot], add_zero, chain, Series.diag]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold T
    rw [show n+1-i = (n-i)+1 by omega]
    rfl
  have hr : ∑ i ∈ range (n+2), R i = Series.apply B u s n (fun _ => x) := by
    rw [sum_range_succ', show R 0 = 0 from rfl, add_zero, Series.apply, Series.diag]
    refine sum_congr rfl fun i _ => ?_
    unfold R
    rw [Nat.succ_sub_succ_eq_sub, hB]
    rfl
  have he : derivative (Series.apply A u) s n (fun _ => x) =
      ∑ i ∈ range (n+2), (T i + R i) :=
    (term_derivative (Series.apply A u s) x (n+1)).unique hd
  rw [sum_add_distrib, ht, hr] at he
  rw [Pi.sub_apply, FormalMultilinearSeries.sub_apply, _root_.sub_apply, he,
    add_sub_cancel_left]

theorem product_derivative (hA : BoundedCoeff l A) (u : Family ι X X) :
    Modulo l a u (derivative (Series.apply A u)) (A ⋄ derivative u) := by
  let L : (X →L[ℝ] X →L[ℝ] E) →L[ℝ] X →L[ℝ] X →L[ℝ] E :=
    (ContinuousLinearMap.flipₗᵢ ℝ X X E).toContinuousLinearEquiv.toContinuousLinearMap
  let B : Family ι X (X →L[ℝ] X →L[ℝ] E) := fun i => L.compFormalMultilinearSeries (derivative A i)
  have hB : BoundedCoeff l B := by
    exact bounded_linear (F := X →L[ℝ] X →L[ℝ] E) (G := X →L[ℝ] X →L[ℝ] E)
      L (bounded_deriv hA)
  refine ⟨B,hB,Close.of_diag (product_derivative_diag (A := A) u B fun _ _ _ => rfl)⟩

theorem factor_derivative (hf : Factor l a (p-q) u A) (ha : PositiveScale l a)
    (hp : BoundedCoeff l p) (hq : BoundedCoeff l q) (hu : BoundedCoeff l u) :
    Modulo l a u (derivative p - derivative q) (A ⋄ derivative u) := by
  have he := ((factor_iff_close (ha.pos.mono fun _ hi => hi.le)).mp hf).2
  have hh := derivative_close he (bounded_sub hp hq)
    (apply_bounded hf.bounded hu) ha
  rw [derivative_sub] at hh
  exact (hh.modulo u).trans (product_derivative hf.bounded u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
