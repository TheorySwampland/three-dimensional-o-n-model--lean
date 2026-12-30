module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Chart.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Kelvin
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Inversion preserves the rapidity parameter. In logarithmic radial
coordinates its action on the remaining variables is the same for
the spacelike and Euclidean charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart

open Critical QFTInfra.Foundation Filter MeasureTheory Set
open Tube (narrow)
open scoped Real ContDiff Topology
open UniqueCFT.Diamond (minkowski)
open Critical.Reconstruction (timeMirror timeMirror_apply)
open Projection (Inside)

def radial (x : Point 2) := Real.exp (x 1)^2 + x 2^2

theorem radial_pos (x : Point 2) : 0 < radial x := by
  unfold radial
  positivity

theorem radial_smooth : ContDiff ℝ ∞ radial := by unfold radial; fun_prop

def flip (x : Point 2) : Point 2 := ![x 0,x 1 - Real.log (radial x),x 2 / radial x]

theorem flip_smooth : ContDiff ℝ ∞ flip := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).sub (radial_smooth.log fun x => (radial_pos x).ne')
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).div radial_smooth fun x => (radial_pos x).ne'

theorem exp_flip (x : Point 2) : Real.exp (flip x 1) = Real.exp (x 1) / radial x := by
  change Real.exp (x 1 - Real.log (radial x)) = _
  rw [Real.exp_sub,Real.exp_log (radial_pos _)]

theorem radial_flip (x : Point 2) : radial (flip x) = (radial x)⁻¹ := by
  have h := (radial_pos x).ne'
  rw [radial,exp_flip]
  change (Real.exp (x 1) / radial x)^2 + (x 2 / radial x)^2 = _
  field_simp
  rfl

theorem flip_twice (x : Point 2) : flip (flip x) = x := by
  have h := (radial_pos x).ne'
  funext i
  fin_cases i
  · rfl
  · change (x 1 - Real.log (radial x)) - Real.log (radial (flip x)) = x 1
    rw [radial_flip,Real.log_inv]
    ring
  · change (x 2 / radial x) / radial (flip x) = x 2
    rw [radial_flip]
    field_simp

theorem flip_domain {x : Point 2} (hx : x ∈ domain) : flip x ∈ domain := hx

theorem hyper_square (t : ℝ) (x : Point 2) :
    minkowski (hyper t x) (hyper t x) = -radial x := by
  unfold minkowski radial
  rw [show hyper t x 2 = x 2 from rfl]
  linear_combination -hyper_radius t x

theorem polar_square (t : ℝ) (x : Point 2) : radius (polar t x) ^ 2 = radial x := by
  rw [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three,
    polar_radius]
  rfl

theorem polar_ne (t : ℝ) (x : Point 2) : polar t x ≠ 0 := by
  intro h
  have hh := polar_square t x
  rw [h] at hh
  exact (radial_pos x).ne' (by simpa [radius] using hh.symm)

theorem flip_hyper (t : ℝ) (x : Point 2) :
    Projection.Inversion.point false (hyper t x) = hyper (-t) (flip x) := by
  rw [Projection.Inversion.point,hyper_square,neg_neg]
  change (radial x)⁻¹ • timeMirror (hyper t x) = _
  funext i
  rw [Pi.smul_apply,smul_eq_mul,timeMirror_apply]
  fin_cases i <;> simp [hyper,exp_flip,QFTInfra.OsterwalderSchraderAxiom.timeReflection,
    show flip x 0 = x 0 from rfl,show flip x 2 = x 2 / radial x from rfl,div_eq_mul_inv] <;> ring

theorem flip_polar (t : ℝ) (x : Point 2) :
    QFTInfra.CFT.inversion (polar t x) = polar t (flip x) := by
  rw [QFTInfra.CFT.inversion,polar_square]
  funext i
  fin_cases i <;> simp [polar,exp_flip,show flip x 0 = x 0 from rfl,
    show flip x 2 = x 2 / radial x from rfl,div_eq_mul_inv] <;> ring

def reflected (Δ : ℝ) {f : RealTest} (hf : HasCompactSupport ⇑f) : RealTest := by
  let e : Point 2 ≃ₜ Point 2 :=
    ⟨⟨flip,flip,flip_twice,flip_twice⟩,flip_smooth.continuous,flip_smooth.continuous⟩
  let u (x : Point 2) := radial x ^ (Δ-3) * f (flip x)
  have hc : HasCompactSupport u := (hf.comp_homeomorph e).mul_left
  have hs : ContDiff ℝ ∞ u :=
    (radial_smooth.rpow_const_of_ne (fun x => (radial_pos x).ne')).mul (f.smooth'.comp flip_smooth)
  exact hc.toSchwartzMap hs

theorem reflected_apply (Δ : ℝ) {f : RealTest} (hf : HasCompactSupport ⇑f) (x : Point 2) :
    reflected Δ hf x = radial x ^ (Δ-3) * f (flip x) := rfl

theorem reflected_support (Δ : ℝ) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    tsupport ⇑(reflected Δ hf) ⊆ flip '' tsupport ⇑f := by
  refine closure_minimal (fun x hx => ⟨flip x,subset_tsupport _ ?_,flip_twice _⟩)
    (hf.isCompact.image flip_smooth.continuous).isClosed
  intro hz
  exact hx (by rw [reflected_apply,hz,mul_zero])

theorem reflected_inside (Δ : ℝ) {f : RealTest} (hf : Inside domain f) :
    Inside domain (reflected Δ hf.1) := by
  refine ⟨(hf.1.isCompact.image flip_smooth.continuous).of_isClosed_subset (isClosed_tsupport _)
    (reflected_support _ _),(reflected_support _ _).trans ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact flip_domain (hf.2 hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Chart
