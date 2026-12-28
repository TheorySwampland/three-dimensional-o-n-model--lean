module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Coefficient

/-! A root inside a rigid region contributes exactly zero. At every
other root, choose any finite local table retaining the whole
cutoff ball. Its cost depends only on the actual retained tuples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Mesh.Root (Trim)
open Mesh.Chain (Jet Flux)
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {h a B M : ℝ}
    {V : Jet} {F : Flux} {n : ℕ}

def Rigid (T : Grid.Table I) (V : Jet) (F : Flux) (M : ℝ) : Prop :=
  ∃ X : Chain.Motion,
    (∀ i, Interaction.radius (T.pos i - T.pos T.root) ≤ M → V (T.pos i) = X) ∧
    ∀ i j k, Interaction.radius (T.pos i - T.pos T.root) ≤ M →
      Interaction.radius (T.pos j - T.pos T.root) ≤ M →
      Interaction.radius (T.pos k - T.pos T.root) ≤ M →
      F (T.pos i) (T.pos j) (T.pos k) = Chain.rigidFlux X (T.pos i) (T.pos j) (T.pos k)

theorem Rigid.zero (hr : Rigid T V F M) (ν : Grid.Law) (m : ℕ) (p : Sample I) :
    row ν T V F M m p = 0 := by
  obtain ⟨X, hv, hf⟩ := hr
  unfold row Chain.rooted
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  next hi =>
    obtain ⟨⟨hm, hroot⟩, _, hdist⟩ := hi
    have h (j : Fin m) : Interaction.radius (T.pos (i j) - T.pos T.root) ≤ M := by
      rw [← hroot]
      exact hdist _ _
    refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left ?_ _
    rw [← Chain.coefficient_rigid X m (T.pos ∘ i) b]
    exact Response.Flux.coefficient_congr (fun j => hv _ (h j))
      (fun j k l => hf _ _ _ (h j) (h k) (h l)) b
  next => rfl

inductive Patch (T : Grid.Table I) (V : Jet) (F : Flux) (M : ℝ) where
  | flat (hr : Rigid T V F M)
  | keep {J : Type} (labels : Fintype J) (U : Grid.Table J) (u : J ↪ I) (hu : Trim T U u M)

namespace Patch

def read (ν : Grid.Law) (p : Sample I) : Patch T V F M → ℝ
  | .flat _ => 0
  | .keep labels U u _ =>
    letI := labels
    row ν U V F M 2 (Trim.restrict u p) + row ν U V F M 3 (Trim.restrict u p)

def cost (ν : Grid.Law) (h a B c : ℝ) (n : ℕ) : Patch T V F M → ℝ
  | .flat _ => 0
  | .keep labels U u _ =>
    letI := labels
    rowCost ν T U u V F h a B c M n 2 + rowCost ν T U u V F h a B c M n 3

def Clear (e : Fin n ↪ I × Fin 2) : Patch T V F M → Prop
  | .flat _ => True
  | .keep _ _ u _ => ∀ j k, u j ≠ (e k).1

theorem bound (D : Patch T V F M) (ht : Bounds ν h a B T)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    MeanAbs (joint ν I).toMeasure (fun p =>
      (row ν T V F M 2 p + row ν T V F M 3 p - D.read ν p) * mark T e c p)
      (D.cost ν h a B c n) := by
  cases D with
  | flat hr =>
    simp only [hr.zero, read, cost, add_zero, sub_zero, zero_mul]
    exact MeanAbs.zero le_rfl
  | keep labels U u hu =>
    let _ := labels
    have hf := row_bound ht hu hh ha hB V F e c
    refine ((hf 2).add (hf 3)).congr ?_
    intro p
    rw [read, ← add_mul, ← add_sub_add_comm]

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
