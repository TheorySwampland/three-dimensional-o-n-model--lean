module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Bracket
import Mathlib.Tactic.Ring

/-! Complex directions on a real test space. The real and imaginary directions are specified separately, including for configurations of several points. -/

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

def step (a b : E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x a + I * fderiv ℝ f x b

def jet (a b : E) (k : ℕ) (f : E → ℂ) := (step a b)^[k] f

theorem jet_zero (a b : E) (f : E → ℂ) : jet a b 0 f = f := rfl

theorem jet_succ (a b : E) (k : ℕ) (f : E → ℂ) :
    jet a b (k+1) f = step a b (jet a b k f) := Function.iterate_succ_apply' ..

theorem jet_last (a b : E) (k : ℕ) (f : E → ℂ) :
    jet a b (k+1) f = jet a b k (step a b f) := Function.iterate_succ_apply ..

theorem smooth_step (a b : E) (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (step a b f) x := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  exact (h.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (h.clm_apply contDiffAt_const))

theorem smooth_jet (a b : E) (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (jet a b k f) x := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [jet_succ]; exact smooth_step a b ih

theorem congr_jet (a b : E) (k : ℕ) (h : f =ᶠ[𝓝 x] g) :
    jet a b k f =ᶠ[𝓝 x] jet a b k g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [jet_succ,jet_succ]
    filter_upwards [ih.eventuallyEq_nhds] with y hy
    rw [step,step,hy.fderiv_eq]

theorem constant_mul (a b : E) (k : ℕ) (c : ℂ) (hf : ContDiffAt ℝ ∞ f x) :
    jet a b k (fun z => c * f z) x = c * jet a b k f x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h : step a b (fun z => c * f z) =ᶠ[𝓝 x] fun z => c * step a b f z := by
      filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
      have hd := (hz.differentiableAt one_ne_zero).hasFDerivAt
      rw [step,step,(hd.const_mul c).fderiv]
      simp only [_root_.smul_apply,smul_eq_mul]
      ring
    rw [jet_last,jet_last,(congr_jet a b k h).eq_of_nhds,ih (smooth_step a b hf)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
