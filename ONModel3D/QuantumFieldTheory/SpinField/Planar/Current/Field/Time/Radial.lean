module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial.Vacuum
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bridge.Definition
import Mathlib.Tactic.Ring

/-! The longitudinal field and the transverse two-leg observable
on a finite graph. Reading the transverse pair before the first
path is exhausted gives the iterated line with a common terminal.
All identities retain the partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial

open NonGaussian StatisticalMechanics.FixedCenter.Four
open Exchange
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) {f : I → ℝ} (hf : 0 ≤ f) (q : Trail.Radius I) {u : ℝ}

theorem mass (hu : 0 ≤ u) :
    Wick.mass (matrix g q) (vector f q u) 1 1 = partition g hf u q := by
  simpa only [one_mul] using (vacuum g hf q hu).full

theorem residual (hu : 0 ≤ u) (x i : I) :
    Reads q (2 * Real.sqrt (q.val x) * Real.sqrt (q.val i))
      (Wick.through (matrix g q) (vector f q u) 1 x i)
      (Trail.line g x i (partition g hf u)) := by
  simpa only [mul_one,Wick.through] using pinned g (vacuum g hf q hu) x i

theorem single (hu : 0 ≤ u) (x i : I) :
    2 * Real.sqrt (q.val x) * Real.sqrt (q.val i) *
      Wick.through (matrix g q) (vector f q u) 1 x i 1 =
      Trail.line g x i (partition g hf u) q :=
  (residual g hf q hu x i).full

theorem transverse (hu : 0 ≤ u) (y i : I) :
    Reads q (2 * Real.sqrt (q.val y) * Real.sqrt (q.val i))
      (Wick.mass (matrix g q) (vector f q u)
        (fun v => (1:ℝ) * v y 1 * v i 1))
      (Trail.line g y i (partition g hf u)) := by
  have ht : Pair.Flat (1 : Fin (2:ℕ+)) (fun _ : I → SpinSpace 2 => (1:ℝ)) :=
    Pair.flat_of_eq fun _ _ _ => rfl
  have he := funext (Pair.two (matrix_symm g q) contDiff_const ht (vector_zero f q u) y i)
  rw [he]
  exact residual g hf q hu y i

theorem double (hu : 0 ≤ u) (x y i : I) :
    4 * Real.sqrt (q.val x) * Real.sqrt (q.val y) * q.val i *
      StatisticalMechanics.FixedCenter.Four.Bridge.M (matrix g q) (vector f q u)
        1 (1 : Fin 2) (Pi.single i 1) x y =
      Trail.line g x i (Trail.line g y i (partition g hf u)) q := by
  have he : 4 * Real.sqrt (q.val x) * Real.sqrt (q.val y) * q.val i =
      2 * Real.sqrt (q.val x) *
        (Real.sqrt (q.val i) * (2 * Real.sqrt (q.val y) * Real.sqrt (q.val i))) := by
    calc
      _ = 4 * Real.sqrt (q.val x) * Real.sqrt (q.val y) * (Real.sqrt (q.val i))^2 :=
        by rw [Real.sq_sqrt (q.property.1 i)]
      _ = _ := by ring
  rw [he]
  simp only [StatisticalMechanics.FixedCenter.Four.Bridge.M,Pi.single_apply,ite_mul,
    one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact (pinned g (transverse g hf q hu y i) x i).full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial
