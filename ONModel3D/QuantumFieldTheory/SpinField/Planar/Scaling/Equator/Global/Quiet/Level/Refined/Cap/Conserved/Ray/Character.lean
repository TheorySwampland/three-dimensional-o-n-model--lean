module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Plane
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Integrate the infinitesimal rotation character by multiplying by its inverse phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}

theorem character_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r => phase r ^ k) (-(k:ℂ) * I * phase t ^ k) t := by
  cases k with
  | zero => simpa using hasDerivAt_const t (1:ℂ)
  | succ k =>
    refine ((phase_deriv t).fun_pow (k+1)).congr_deriv ?_
    rw [Nat.add_sub_cancel,pow_succ]
    ring

theorem character {h : ℝ → ℂ} (k : ℕ)
    (hd : ∀ t, HasDerivAt h (-(k:ℂ) * I * h t) t) (t : ℝ) :
    h t = phase t ^ k * h 0 := by
  let g (s : ℝ) := phase (-s) ^ k * h s
  have hg (s) : HasDerivAt g 0 s := by
    have hm := (character_deriv k (-s)).scomp s (hasDerivAt_id' s).neg
    refine (hm.mul (hd s)).congr_deriv ?_
    simp only [Function.comp_apply,neg_smul,one_smul]
    ring
  have he := is_const_of_deriv_eq_zero (f := g) (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [g,neg_zero,phase_zero,one_pow,one_mul] at he
  rw [← he,← mul_assoc,← mul_pow,phase_cancel,one_pow,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
