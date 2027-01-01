module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Disk
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-! Group the finite expansion by total registered size and
transport differentiation through this grouping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Projection Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {H : Finset Y → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    {v : ↥(c.space ℂ G)} {z : ↥(d.space ℂ H)}
    {r : X → ℝ} {s : Y → ℝ} {A B : ℝ}

variable {f : ↥(c.space ℂ G) → ↥(d.space ℂ H)} {k : ℕ}

variable {R M : ℝ}

structure Expansion (r : X → ℝ) (s : Y → ℝ) (f : ↥(c.space ℂ G) → ↥(d.space ℂ H))
    (R M : ℝ) where
  support : Finset ℕ
  terms : ℕ → ↥(c.space ℂ G) → ↥(d.space ℂ H)
  sum : ∀ x, f x = ∑ k ∈ support, terms k x
  region : ∀ k ∈ support, Cone r s k (terms k)
  bound : ∀ k ∈ support, Cauchy.Disk (terms k) (5*R) (exp (-(k:ℝ))*M)

namespace Expansion

variable (h : Expansion r s f R M) {x : ↥(c.space ℂ G)}

theorem apply_derivative (hr : 0 < R) (hx : ‖x‖ ≤ R) (v : ↥(c.space ℂ G)) :
    fderiv ℂ f x v = ∑ k ∈ h.support, fderiv ℂ (h.terms k) x v := by
  conv_lhs => rw [funext h.sum]
  rw [fderiv_fun_sum,_root_.sum_apply]
  exact fun k hk => ((h.bound k hk).analytic _ (by linarith)).differentiableAt

theorem subtract (hr : 0 < R) (hx : ‖x‖ ≤ R) (v : ↥(c.space ℂ G)) :
    (fderiv ℂ f x - fderiv ℂ f 0) v =
      ∑ k ∈ h.support, (fderiv ℂ (h.terms k) x - fderiv ℂ (h.terms k) 0) v := by
  rw [_root_.sub_apply,h.apply_derivative hr hx,
    h.apply_derivative hr (show ‖(0 : ↥(c.space ℂ G))‖ ≤ R by simpa using hr.le),
    ← sum_sub_distrib]
  rfl

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
