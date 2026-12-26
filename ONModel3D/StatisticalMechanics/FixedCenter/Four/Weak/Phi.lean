module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak.Kernel

/-! Smoothness and the two Gaussian derivative identities for the exact density.
The record argument comes first in the joint continuity statements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory Elliptic
open Noise (phi)
open scoped ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] (S : Finset T)

omit [DecidableEq T] in
theorem phi_contDiff : ContDiff ℝ ∞
    (fun p : (S → ℝ) × (T → ℝ) => phi S p.2 p.1) := by
  simp only [phi_exp, exponent]
  fun_prop

omit [Fintype T] [DecidableEq T] in
theorem smooth_phi (Y : T → ℝ) : ContDiff ℝ ∞ (phi S Y) := by
  have he : ContDiff ℝ ∞ (exponent S Y) :=
    ContDiff.sum fun i _ => contDiff_const.mul
      (((contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const).pow 2)
  rw [funext (phi_exp S Y)]
  exact contDiff_const.mul he.exp

omit [Fintype T] in
theorem D_phi (Y : T → ℝ) (i : S) (ξ : S → ℝ) :
    D i (phi S Y) ξ = -(ξ i - Y i) * phi S Y ξ := by
  rw [D, (derivative_phi S Y ξ).fderiv, smul_apply, gradient_single]
  simp only [smul_eq_mul]
  ring

omit [Fintype T] in
theorem DD_phi (Y : T → ℝ) (i j : S) (ξ : S → ℝ) :
    D i (D j (phi S Y)) ξ =
      ((ξ i - Y i) * (ξ j - Y j) - if i = j then 1 else 0) * phi S Y ξ := by
  have hd (x : S → ℝ) := (hasFDerivAt_apply (𝕜 := ℝ) j x).const_sub (Y j)
  have h₁ : Differentiable ℝ (fun x : S → ℝ => Y j - x j) := fun x => (hd x).differentiableAt
  have h₂ : Differentiable ℝ (phi S Y) := fun x => (derivative_phi S Y x).differentiableAt
  have h₃ (x : S → ℝ) : D j (phi S Y) x = (Y j - x j) * phi S Y x := by
    rw [D_phi, neg_sub]
  have h₄ : D i (fun x : S → ℝ => Y j - x j) ξ = -(if i = j then 1 else 0) := by
    rw [D, (hd ξ).fderiv]
    simp [Pi.single_apply, eq_comm]
  rw [funext h₃, D_mul h₁ h₂, h₄, D_phi]
  ring

theorem continuous_D_phi (i : S) :
    Continuous (fun p : (S → ℝ) × (T → ℝ) => D i (phi S p.2) p.1) := by
  simp only [D_phi]
  exact (((continuous_apply i).comp continuous_fst).sub
    ((continuous_apply (i : T)).comp continuous_snd)).neg.mul (phi_contDiff S).continuous

theorem continuous_DD_phi (i j : S) :
    Continuous (fun p : (S → ℝ) × (T → ℝ) => D i (D j (phi S p.2)) p.1) := by
  have hc (k : S) : Continuous (fun p : (S → ℝ) × (T → ℝ) => p.1 k - p.2 k) :=
    ((continuous_apply k).comp continuous_fst).sub ((continuous_apply (k : T)).comp continuous_snd)
  simp only [DD_phi]
  exact (((hc i).mul (hc j)).sub continuous_const).mul (phi_contDiff S).continuous

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
