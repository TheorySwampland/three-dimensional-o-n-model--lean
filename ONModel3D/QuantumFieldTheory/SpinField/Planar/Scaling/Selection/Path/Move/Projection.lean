module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Step
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Read the column derivative from the same table as the response.
The projection is constant, so centering the column has no effect on
the positive coefficients or on its formal derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

open Secant

def fixed (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : E →L[ℝ] F) : Family ι X (E →L[ℝ] F) :=
  fun _ => constFormalMultilinearSeries ℝ X P

theorem column_partial (P : E →L[ℝ] F) (p : Family ι X E) (i : ι) (n : ℕ) (v : X) :
    (column P p i).derivSeries.partialSum n v =
      P.comp ((p i).derivSeries.partialSum n v) := by
  have hd := P.hasFDerivAt.comp v ((derivative_partialSum (p i) n v).sub_const (origin (p i)))
  have he : (P ∘ fun x => (p i).partialSum (n+1) x - origin (p i)) =
      (column P p i).partialSum (n+1) := by
    funext x
    exact (column_jet P p n (fun _ => x) i).symm
  rw [he] at hd
  exact (derivative_partialSum _ n v).unique hd

theorem column_derivative (P : E →L[ℝ] F) (p : Family ι X E) :
    Close l a (derivative (column P p)) (fixed X P ⋄ derivative p) := by
  refine Close.of_diag fun i n v => ?_
  rw [chain, Series.diag, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n)), Nat.sub_zero]
  · change (column P p i).derivSeries n (fun _ => v) =
      P.comp ((p i).derivSeries n (fun _ => v))
    ext z
    have h₀ := congrArg (fun L : X →L[ℝ] F => L z) (column_partial P p i n v)
    have h₁ := congrArg (fun L : X →L[ℝ] F => L z) (column_partial P p i (n+1) v)
    simp only [FormalMultilinearSeries.partialSum, ContinuousLinearMap.comp_apply] at h₀
    simp only [FormalMultilinearSeries.partialSum, ContinuousLinearMap.comp_apply,
      sum_range_succ, _root_.add_apply, map_add] at h₁
    rw [h₀] at h₁
    exact add_left_cancel h₁
  intro j _ hj
  rw [fixed, constFormalMultilinearSeries_apply_of_ne_zero hj, _root_.zero_apply,
    map_zero, _root_.zero_apply]

variable {R : Family ι X (X →L[ℝ] U)} {T : Family ι X (U →L[ℝ] E)}
    {W : Family ι X (F →L[ℝ] E)} {u : Family ι X X}

theorem project (P : E →L[ℝ] F) (h : Modulo l a u (derivative p) (T ⋄ R)) :
    Modulo l a u (derivative (column P p)) ((fixed X P ⋄ T) ⋄ R) := by
  have hc : BoundedCoeff l (fixed X P : Family ι X (E →L[ℝ] F)) := bounded_constant _
  exact ((column_derivative P p).modulo u).trans
    ((h.after hc).trans ((chain_assoc _ _ _).symm.modulo u))

theorem table (P : E →L[ℝ] F) (h : Modulo l a u (derivative p) (T ⋄ R))
    (hw : Modulo l a u (W ⋄ fixed X P ⋄ T) T)
    (hW : BoundedCoeff l W) (hR : BoundedCoeff l R) :
    Modulo l a u (derivative p) (W ⋄ derivative (column P p)) :=
  h.trans (((hw.symm.before hR).trans ((chain_assoc _ _ _).modulo u)).trans
    ((project P h).after hW).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
