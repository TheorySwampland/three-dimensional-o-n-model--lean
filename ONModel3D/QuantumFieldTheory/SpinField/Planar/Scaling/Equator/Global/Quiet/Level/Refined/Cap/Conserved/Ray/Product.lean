module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Linear
import Mathlib.Tactic.Ring

/-! The real Fréchet derivative obeys the complex product rule after combining the two chosen directions. -/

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

theorem product (a b : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    step a b (fun z => f z * g z) x = step a b f x * g x + f x * step a b g x := by
  have he (v : E) : fderiv ℝ (fun z => f z * g z) x v =
      fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
    have h := (through hf v).fun_mul (through hg v)
    simp only [zero_smul,add_zero] at h
    exact (through (hf.mul hg) v).unique h
  rw [step,step,step,he,he]
  ring

theorem power (a b : E) (k : ℕ) (hf : DifferentiableAt ℝ f x) :
    step a b (fun z => f z ^ k) x = k * f x ^ (k-1) * step a b f x := by
  have he (v : E) : fderiv ℝ (fun z => f z ^ k) x v =
      k * f x ^ (k-1) * fderiv ℝ f x v := by
    have h := (through hf v).fun_pow k
    simp only [zero_smul,add_zero] at h
    exact (through (hf.pow k) v).unique h
  rw [step,step,he,he]
  ring

theorem constant_step (a b : E) (c : ℂ) (hf : DifferentiableAt ℝ f x) :
    step a b (fun z => c * f z) x = c * step a b f x := by
  rw [product _ _ (differentiableAt_const c) hf]
  simp [step]

theorem jet_linear (a b : E) (L : E →L[ℝ] ℂ) (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) :
    jet a b (k+1) (fun z => L z * f z) x =
      ((k+1:ℕ):ℂ) * (L a + I * L b) * jet a b k f x + L x * jet a b (k+1) f x := by
  induction k generalizing f with
  | zero =>
    change step a b (fun z => L z * f z) x = _ * _ * f x + L x * step a b f x
    rw [product _ _ L.differentiableAt (hf.differentiableAt (by simp)),
      step,L.hasFDerivAt.fderiv]
    simp
  | succ k ih =>
    have he : step a b (fun z => L z * f z) =ᶠ[𝓝 x]
        fun z => (L a + I * L b) * f z + L z * step a b f z := by
      filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
      rw [product _ _ L.differentiableAt (hz.differentiableAt one_ne_zero),
        step,L.hasFDerivAt.fderiv]
    have hs := smooth_step a b hf
    rw [jet_last,(congr_jet _ _ _ he).eq_of_nhds,
      jet_add _ _ _ (contDiffAt_const.mul hf) (L.contDiff.contDiffAt.mul hs),
      constant_mul _ _ _ _ hf,ih hs,← jet_last,← jet_last]
    push_cast
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
