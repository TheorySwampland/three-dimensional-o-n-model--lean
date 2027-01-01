module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Velocity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Move the derivative of the source to the true point reading.
No spatial derivative acts on the lattice tensor or the mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

variable {σ : SpinConfiguration 2}

def current (F : Frame) (a : Velocity) (i : Fin 3) (σ : SpinConfiguration 2) (x : Point 2) :=
  F.point x σ * a.value x i

def divergence (F : Frame) (a : Velocity) (i : Fin 3) (σ : SpinConfiguration 2) (x : Point 2) :=
  fderiv ℝ (current F a i σ) x (Pi.single i 1)

theorem current_smooth (hρ : 0 < F.ρ) (a : Velocity) (i : Fin 3) (σ : SpinConfiguration 2) :
    ContDiff ℝ 1 (current F a i σ) :=
  ((Frame.point_smooth hρ σ).of_le (by simp)).mul (smooth_value a i)

theorem divergence_eq (hρ : 0 < F.ρ) (a : Velocity) (i : Fin 3)
    (σ : SpinConfiguration 2) (x : Point 2) :
    divergence F a i σ x =
      F.point x σ * a.weight x + a.value x i * derivative F x i σ := by
  have hx := ((Frame.point_smooth hρ σ).differentiable (by simp) x).hasFDerivAt
  have hv := ((smooth_value a i).differentiable one_ne_zero x).hasFDerivAt
  unfold divergence current
  rw [(hx.fun_mul hv).fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,diagonal,derivative]

theorem current_parts (h : Regular B D M f ω) (hρ : 0 < F.ρ)
    (a : Velocity) (i : Fin 3) (σ : SpinConfiguration 2) :
    let G := current F a i σ
    let e : Point 2 := Pi.single i 1
    Integrable (fun x => G x * fderiv ℝ f x e) ∧
    Integrable (fun x => divergence F a i σ x * f x) ∧
    (∫ x, G x * fderiv ℝ f x e) = -∫ x, divergence F a i σ x * f x := by
  intro G e
  have hg : ContDiff ℝ 1 G := current_smooth hρ a i σ
  have hl : Integrable (fun x => G x * fderiv ℝ f x e) :=
    (hg.continuous.mul ((h.smooth.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (h.compact.fderiv_apply ℝ e).mul_left
  have hr : Integrable (fun x => fderiv ℝ G x e * f x) :=
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left
  have hi : Integrable (fun x => G x * f x) := (hg.continuous.mul h.smooth.continuous).integrable_of_hasCompactSupport
    h.compact.mul_left
  exact ⟨hl,hr,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hr hl hi
    (fun x _ => hg.differentiable one_ne_zero x) (fun x _ => h.smooth.differentiable one_ne_zero x)⟩

theorem current_sum (F : Frame) (a : Velocity) (σ : SpinConfiguration 2)
    (f : Point 2 → ℝ) (x : Point 2) :
    ∑ i, current F a i σ x * fderiv ℝ f x (Pi.single i 1) =
      F.point x σ * fderiv ℝ f x (a.value x) := by
  rw [coordinates]
  simp only [current,mul_assoc,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
