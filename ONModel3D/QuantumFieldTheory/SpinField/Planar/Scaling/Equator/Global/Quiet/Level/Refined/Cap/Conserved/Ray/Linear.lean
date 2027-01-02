module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Differential
import Mathlib.Tactic.Ring

/-! Linear combinations and local changes of the tested function commute with each fixed complex directional derivative. -/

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

theorem jet_add (a b : E) (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    jet a b k (fun z => f z + g z) x = jet a b k f x + jet a b k g x := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have h : step a b (fun z => f z + g z) =ᶠ[𝓝 x] fun z => step a b f z + step a b g z := by
      filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp),
        (hg.of_le (m := 1) (by simp)).eventually (by simp)] with z hz hz'
      rw [step,step,step,((hz.differentiableAt one_ne_zero).hasFDerivAt.fun_add
        (hz'.differentiableAt one_ne_zero).hasFDerivAt).fderiv]
      simp only [_root_.add_apply]
      ring
    rw [jet_last,jet_last,jet_last,(congr_jet a b k h).eq_of_nhds,
      ih (smooth_step a b hf) (smooth_step a b hg)]

theorem jet_sub (a b : E) (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    jet a b k (fun z => f z - g z) x = jet a b k f x - jet a b k g x := by
  have h : (fun z => f z - g z) = fun z => f z + (-1) * g z := by
    simp only [neg_one_mul,sub_eq_add_neg]
  rw [h,jet_add a b k hf (contDiffAt_const.mul hg),constant_mul _ _ _ _ hg,
    neg_one_mul,sub_eq_add_neg]

theorem jet_swap (a b : E) (k : ℕ) (hf : ContDiffAt ℝ ∞ f x) :
    jet (-a) (-b) k f x = (-1:ℂ)^k * jet a b k f x := by
  induction k generalizing f with
  | zero => rw [jet_zero,jet_zero,pow_zero,one_mul]
  | succ k ih =>
    have he : step (-a) (-b) f = fun z => (-1) * step a b f z := by
      funext z
      rw [step,step,map_neg,map_neg]
      ring
    rw [jet_last,jet_last,he,constant_mul _ _ _ _ (smooth_step a b hf),
      ih (smooth_step a b hf),pow_succ',mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
