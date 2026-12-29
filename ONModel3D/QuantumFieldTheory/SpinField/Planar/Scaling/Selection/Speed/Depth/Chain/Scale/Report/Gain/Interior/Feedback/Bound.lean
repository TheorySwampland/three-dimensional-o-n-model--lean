module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Feedback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Reverse
import Mathlib.Tactic.NormNum

/-! Bounds for the finite feedback and for changing the test sent into it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Finset Reference
open Meet.Reading
open Meet.Taylor (table kernel)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

private theorem mean_mul_bound {Ω : Type} [Fintype Ω] (q : Law Ω) (F G : Ω → ℝ) :
    |q.mean (fun x => F x * G x)| ≤
      Real.sqrt (q.mean (fun x => F x ^ 2)) * Real.sqrt (q.mean (fun x => G x ^ 2)) := by
  let P : Meet.Pair := ⟨Ω, univ, q.mass, q.mass, fun x _ => (q.positive x).le,
    fun x _ => (q.positive x).le⟩
  refine (q.abs_mean_le (fun x => F x * G x)).trans ?_
  simp only [Law.mean, abs_mul, ← mul_assoc]
  exact Meet.Clipping.weighted P F G

theorem feedback_le {Ω Γ : Type} [Fintype Ω] [Fintype Γ] (q : Law Ω) (K : Ω → Law Γ)
    (G F : Ω → ℝ) :
    |Meet.Coefficient.feedback q K G F| ≤
      2 * Real.sqrt (q.mean (fun x => F x ^ 2)) * Real.sqrt (q.mean (fun x => G x ^ 2)) := by
  let U := fun x => (K x).mean (fun y => (q.posterior K y).mean F)
  have hU : q.mean (fun x => U x ^ 2) ≤ q.mean (fun x => F x ^ 2) := by
    simpa only [Real.rpow_two, sq_abs, U] using pre_rpow q K F (by norm_num : (1 : ℝ) ≤ 2)
  rw [Variation.covariance]
  change |q.mean (fun x => F x * G x) - q.mean (fun x => U x * G x)| ≤ _
  let a := Real.sqrt (q.mean (fun x => F x ^ 2))
  let b := Real.sqrt (q.mean (fun x => G x ^ 2))
  calc
    _ ≤ |q.mean (fun x => F x * G x)| + |q.mean (fun x => U x * G x)| := abs_sub _ _
    _ ≤ a * b + Real.sqrt (q.mean (fun x => U x ^ 2)) * b :=
      add_le_add (mean_mul_bound q F G) (mean_mul_bound q U G)
    _ ≤ a * b + a * b := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hU) (Real.sqrt_nonneg _))
    _ = _ := by rw [two_mul, add_mul]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : ℕ} {K : Channel (width r) A} {q : Letters A}

theorem change (hc : Meet.Mixing.Interior K) (hq : ∀ W x, 0 < entries q W x)
    (s : ℕ) (F F₀ : Word A s → ℝ) (G : Word A (Tree.combine s r) → ℝ) :
    let V := box (Tree.combine s r)
    let h : box s ⊆ V := Critical.Cut.box_subset (Tree.le_combine s r)
    let P := table q hq V
    let C := kernel (Meet.Terminal.support hc s)
    |Meet.Coefficient.feedback P C G (fun x => F (project h x)) -
      Meet.Coefficient.feedback P C G (fun x => F₀ (project h x))| ≤
      2 * ‖(Hilbert.tests q).expand (box s) F - (Hilbert.tests q).expand (box s) F₀‖ *
        Meet.Mixing.second q V G := by
  intro V h P C
  let f := (F - F₀) ∘ project h
  have hsub : Meet.Coefficient.feedback P C G (fun x => F (project h x)) -
      Meet.Coefficient.feedback P C G (fun x => F₀ (project h x)) =
      Meet.Coefficient.feedback P C G f :=
    (map_sub (Meet.Coefficient.feedback P C G) _ _).symm
  have hs : Real.sqrt (P.mean (fun x => f x ^ 2)) =
      ‖(Hilbert.tests q).expand (box s) F - (Hilbert.tests q).expand (box s) F₀‖ := by
    change Meet.Mixing.second q V f = _
    rw [Meet.Fisher.expand_second hq]
    change ‖(Hilbert.tests q).expand V ((F - F₀) ∘ project h)‖ = _
    rw [← Tests.expand_refine _ h, Tests.expand_sub]
  rw [hsub]
  exact (feedback_le P C G f).trans_eq (congrArg (fun z => 2 * z * Meet.Mixing.second q V G) hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
